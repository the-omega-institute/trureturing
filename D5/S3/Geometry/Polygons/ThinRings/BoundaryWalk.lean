/- GID: D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/BoundaryWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Supporting lines and edge lengths for the zonotope boundary. -/

module

public import D5.S3.Geometry.Polygons.MehrdadThinRing
import all D5.S3.Geometry.Polygons.ThinRings.FacetProfiles
import all D5.S3.Geometry.Polygons.ThinRings.SectorSeparation
import all D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Max

/-! Supporting lines and edge lengths for the zonotope boundary. -/

open scoped BigOperators Pointwise

namespace MehrdadZonotopeRows

open MehrdadThinRing

open MehrdadFacets in
/-- The height accumulated by the upward edges of strictly smaller slope.
The slope parameter is the left-edge slope plus one. -/
noncomputable def prefixHeight (n : ℕ) (c : ℝ) : ℝ := by
  classical
  exact ∑ d ∈ (generators n).filter (fun d => cost d < c), (height n d : ℝ)

open MehrdadFacets in
/-- The height accumulated through the edges at the given slope. -/
noncomputable def throughHeight (n : ℕ) (c : ℝ) : ℝ := by
  classical
  exact ∑ d ∈ (generators n).filter (fun d => cost d ≤ c), (height n d : ℝ)

open MehrdadFacets in
private noncomputable def prefixAllocation (n : ℕ) (c : ℝ) (d : Direction) : ℝ := by
  classical
  exact if cost d < c then height n d else 0

open MehrdadFacets in
private theorem sum_prefix (n : ℕ) (c : ℝ) :
    (∑ d ∈ generators n, prefixAllocation n c d) = prefixHeight n c := by
  classical
  simp [prefixHeight, prefixAllocation, Finset.sum_filter]

open MehrdadFacets in
private theorem sum_slope (n : ℕ) (c : ℝ) :
    (∑ d ∈ (generators n).filter (fun d => cost d = c), (height n d : ℝ)) =
      throughHeight n c - prefixHeight n c := by
  classical
  unfold throughHeight prefixHeight
  have h : ((generators n).filter fun d => cost d ≤ c) =
      ((generators n).filter fun d => cost d < c) ∪ ((generators n).filter fun d => cost d = c) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hd, hc⟩
      rcases lt_or_eq_of_le hc with hl | he
      · exact Or.inl ⟨hd, hl⟩
      · exact Or.inr ⟨hd, he⟩
    · rintro (⟨hd, hl⟩ | ⟨hd, he⟩)
      · exact ⟨hd, hl.le⟩
      · exact ⟨hd, he.le⟩
  rw [h, Finset.sum_union]
  · ring
  · apply Finset.disjoint_left.mpr
    intro d hd he
    exact (Finset.mem_filter.mp hd).2.ne (Finset.mem_filter.mp he).2

open MehrdadFacets in
/-- The starting abscissa of an edge in the increasing-slope left boundary walk. -/
noncomputable def prefixX (n : ℕ) (c : ℝ) : ℝ :=
  (diagonalLevel n : ℝ) - prefixHeight n c + objective n (prefixAllocation n c)

open MehrdadFacets in
/-- The section of the real left boundary from the prefix height to the next height
has slope `c - 1`, where `c` is the generator cost. -/
theorem left_walk_edge {n : ℕ} (hn : 1 ≤ n) {c y : ℝ}
    (hy : prefixHeight n c ≤ y) (hy' : y ≤ throughHeight n c) :
    let x := prefixX n c + (c - 1) * (y - prefixHeight n c)
    (x, y) ∈ hull n ∧ ∀ u : ℝ, (u, y) ∈ hull n → x ≤ u := by
  classical
  let a := prefixAllocation n c
  let H := throughHeight n c - prefixHeight n c
  have hH : 0 ≤ H := sub_nonneg.mpr (hy.trans hy')
  let q := y - prefixHeight n c
  have hq : 0 ≤ q := sub_nonneg.mpr hy
  have hq' : q ≤ H := sub_le_sub_right hy' _
  let θ := q / H
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hq hH, ?_⟩
    by_cases he : H = 0
    · simp [θ, he]
    · exact (div_le_one (lt_of_le_of_ne hH (Ne.symm he))).mpr hq'
  have ht : θ * H = q := by
    by_cases he : H = 0
    · have hq₀ : q = 0 := le_antisymm (hq'.trans_eq he) hq
      simp [he, hq₀]
    · exact div_mul_cancel₀ _ he
  let b (d : Direction) : ℝ := if cost d = c then (height n d : ℝ) else 0
  let w (d : Direction) : ℝ := a d + θ * b d
  have hsumB : (∑ d ∈ generators n, b d) = H := by
    simpa [b, H, Finset.sum_filter] using sum_slope n c
  have hsumW : (∑ d ∈ generators n, w d) = y := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hsumB, ht]
    change (∑ d ∈ generators n, prefixAllocation n c d) + q = y
    rw [sum_prefix]
    dsimp [q]
    ring
  have hw : Feasible n y w := by
    refine ⟨?_, hsumW⟩
    intro d _
    rcases lt_trichotomy (cost d) c with hl | he | hg
    · simp [w, a, prefixAllocation, b, hl, hl.ne]
    · simp only [w, a, prefixAllocation, b, he, lt_self_iff_false, ite_false, ite_true, zero_add]
      refine ⟨mul_nonneg hθ.1 (Nat.cast_nonneg _), ?_⟩
      simpa using mul_le_mul_of_nonneg_right hθ.2 (Nat.cast_nonneg (α := ℝ) (height n d))
    · simp [w, a, prefixAllocation, b, not_lt.mpr hg.le, hg.ne']
  have hdiff (v u : Direction → ℝ) :
      objective n v - objective n u = ∑ d ∈ generators n, cost d * (v d - u d) := by
    rw [objective, objective, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hobjective : objective n w = objective n a + c * q := by
    apply sub_eq_iff_eq_add'.mp
    rw [hdiff, ← ht, ← hsumB, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases he : cost d = c <;> simp [w, b, he]
  have hminimal (v : Direction → ℝ) (hv : Feasible n y v) :
      objective n w ≤ objective n v := by
    apply sub_nonneg.mp
    rw [hdiff]
    have heq : (∑ d ∈ generators n, cost d * (v d - w d)) =
        ∑ d ∈ generators n, (cost d - c) * (v d - w d) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hv.2, hsumW]
      ring
    rw [heq]
    apply Finset.sum_nonneg
    intro d hd
    rcases lt_trichotomy (cost d) c with hl | he | hg
    · have hwd : w d = height n d := by simp [w, a, prefixAllocation, b, hl, hl.ne]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le)
        (sub_nonpos.mpr (hwd ▸ (hv.1 d hd).2))
    · simp [he]
    · have hwd : w d = 0 := by simp [w, a, prefixAllocation, b, not_lt.mpr hg.le, hg.ne']
      rw [hwd, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hg.le) (hv.1 d hd).1
  dsimp only
  have hx : prefixX n c + (c - 1) * (y - prefixHeight n c) =
      supportLevel n - y + MehrdadFacets.objective n w := by
    rw [prefixX, supportLevel_eq hn, hobjective]
    dsimp [a, q]
    ring
  rw [hx]
  refine ⟨(mem_hull_iff_allocation hn _ y).mpr
    ⟨w, hw, 0, ⟨le_rfl, Nat.cast_nonneg _⟩, by simp⟩, ?_⟩
  intro u hu
  obtain ⟨v, hv, t, ht, rfl⟩ := (mem_hull_iff_allocation hn _ y).mp hu
  linarith [hminimal v hv, ht.1]

open MehrdadFacets in
/-- Every height belongs to an edge interval of the increasing-slope walk. -/
theorem left_walk_covers {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ width n) :
    ∃ d ∈ generators n, prefixHeight n (cost d) ≤ y ∧ y ≤ throughHeight n (cost d) := by
  classical
  let s := generators n
  let t := s.filter fun d => y ≤ throughHeight n (cost d)
  have hs : s.Nonempty := ⟨diagonal, diagonal_mem hn⟩
  obtain ⟨a, ha, hamax⟩ := s.exists_max_image cost hs
  have hfull : s.filter (fun d => cost d ≤ cost a) = s := Finset.filter_true_of_mem hamax
  have hat : a ∈ t := by
    apply Finset.mem_filter.mpr
    refine ⟨ha, ?_⟩
    unfold throughHeight
    change y ≤ ∑ d ∈ s.filter (fun d => cost d ≤ cost a), (height n d : ℝ)
    rw [hfull, ← Nat.cast_sum]
    exact hy'
  obtain ⟨d, hd, hdmin⟩ := t.exists_min_image cost ⟨a, hat⟩
  refine ⟨d, (Finset.mem_filter.mp hd).1, ?_, (Finset.mem_filter.mp hd).2⟩
  by_cases hz : (s.filter fun g => cost g < cost d).Nonempty
  · obtain ⟨b, hb, hbmax⟩ := (s.filter fun g => cost g < cost d).exists_max_image cost hz
    obtain ⟨hbs, hbd⟩ := Finset.mem_filter.mp hb
    have he : (s.filter fun g => cost g ≤ cost b) = s.filter fun g => cost g < cost d := by
      ext g
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hg, h⟩ => ⟨hg, h.trans_lt hbd⟩,
        fun ⟨hg, h⟩ => ⟨hg, hbmax g (Finset.mem_filter.mpr ⟨hg, h⟩)⟩⟩
    have hbt : b ∉ t := fun hh => hbd.not_ge (hdmin b hh)
    have hlt : throughHeight n (cost b) < y := by
      exact lt_of_not_ge fun hh => hbt (Finset.mem_filter.mpr ⟨hbs, hh⟩)
    have hh : throughHeight n (cost b) = prefixHeight n (cost d) := by
      unfold throughHeight prefixHeight
      change (∑ g ∈ s.filter (fun g => cost g ≤ cost b), (height n g : ℝ)) = _
      rw [he]
    exact hh ▸ hlt.le
  · have hzero : s.filter (fun g => cost g < cost d) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
    unfold prefixHeight
    change (∑ g ∈ s.filter (fun g => cost g < cost d), (height n g : ℝ)) ≤ y
    rw [hzero, Finset.sum_empty]
    exact hy

open MehrdadFacets in
private theorem left_walk_support {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {x y : ℝ}
    (hp : (x,y) ∈ hull n) :
    prefixX n c + (c - 1) * (y - prefixHeight n c) ≤ x := by
  classical
  obtain ⟨w, hw, t, ht, hx⟩ := (mem_hull_iff_allocation hn x y).mp hp
  let a := prefixAllocation n c
  have hnneg : 0 ≤ ∑ d ∈ generators n, (cost d - c) * (w d - a d) := by
    apply Finset.sum_nonneg
    intro d hd
    by_cases h : cost d < c
    · have ha : a d = height n d := by simp [a, prefixAllocation, h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (ha ▸ (hw.1 d hd).2))
    · have ha : a d = 0 := by simp [a, prefixAllocation, h]
      rw [ha, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (hw.1 d hd).1
  have he : (∑ d ∈ generators n, (cost d - c) * (w d - a d)) =
      objective n w - objective n a - c * (y - prefixHeight n c) := by
    have hh : (∑ d ∈ generators n, cost d * (w d - a d)) =
        objective n w - objective n a := by
      rw [objective, objective, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hh, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.2, sum_prefix]
  rw [he] at hnneg
  unfold prefixX
  rw [← supportLevel_eq hn]
  change supportLevel n - prefixHeight n c + objective n a + _ ≤ x
  linarith [ht.1]

/-- The affine line supporting the left walk at the given slope parameter. -/
noncomputable def walkLine (n : ℕ) (c y : ℝ) : ℝ :=
  prefixX n c + (c - 1) * (y - prefixHeight n c)

open MehrdadFacets in
/-- The exact finite affine halfplane representation arising from the sorted walk. -/
theorem mem_hull_iff_walk_halfplanes {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    (x,y) ∈ hull n ↔
      y ∈ Set.Icc 0 (width n : ℝ) ∧
        ∀ d ∈ generators n, walkLine n (cost d) y ≤ x ∧
          x ≤ (width n : ℝ) - walkLine n (cost d) y := by
  constructor
  · intro h
    refine ⟨(exists_hull_on_row_iff hn y).mp ⟨x, h⟩, fun d _ => ⟨left_walk_support hn _ h, ?_⟩⟩
    have hr := left_walk_support hn (cost d) ((hull_reflect_x hn).mpr h)
    unfold walkLine
    linarith
  · rintro ⟨hy, hs⟩
    obtain ⟨d, hd, h₀, h₁⟩ := left_walk_covers hn hy.1 hy.2
    have hl : (walkLine n (cost d) y, y) ∈ hull n := (left_walk_edge hn h₀ h₁).1
    have hr := (hull_reflect_x hn).mpr hl
    have hx := hs d hd
    apply (convex_hull_rows n).segment_subset hl hr
    rw [← Prod.image_mk_segment_left, segment_eq_Icc (hx.1.trans hx.2)]
    exact ⟨x, hx, rfl⟩

private theorem walkLine_continuous (n : ℕ) (c : ℝ) :
    Continuous (walkLine n c) := by
  unfold walkLine
  fun_prop

open MehrdadFacets in
def strictWalk (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Ioo 0 (width n : ℝ)} ∩
    ⋂ d ∈ generators n,
      {p | walkLine n (cost d) p.2 < p.1 ∧ p.1 < (width n : ℝ) - walkLine n (cost d) p.2}

open MehrdadFacets in
private theorem isOpen_strictWalk (n : ℕ) : IsOpen (strictWalk n) := by
  apply (isOpen_Ioo.preimage continuous_snd).inter
  apply isOpen_biInter_finset
  intro d _
  have h := (walkLine_continuous n (cost d)).comp
    (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2))
  exact (isOpen_lt h (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1))).inter
    (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1))
      (continuous_const.sub h))

open MehrdadFacets in
private theorem strictWalk_subset {n : ℕ} (hn : 1 ≤ n) : strictWalk n ⊆ hull n := by
  rintro ⟨x,y⟩ ⟨hy, h⟩
  apply (mem_hull_iff_walk_halfplanes hn x y).mpr
  exact ⟨⟨hy.1.le, hy.2.le⟩, fun d hd =>
    let hs := Set.mem_iInter₂.mp h d hd
    ⟨hs.1.le, hs.2.le⟩⟩

private theorem interior_fst_room {K : Set (ℝ × ℝ)} {x y : ℝ}
    (h : (x,y) ∈ interior K) :
    ∃ ε > 0, (x - ε, y) ∈ K ∧ (x + ε, y) ∈ K := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨r / 2, by positivity, hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self]
    rw [show x - r / 2 - x = -(r / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    exact max_lt (by linarith) hr
  · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self]
    rw [show x + r / 2 - x = r / 2 by ring, abs_of_pos (by positivity)]
    exact max_lt (by linarith) hr

open MehrdadFacets in
/-- The hull interior is the intersection of the strict walk halfplanes. -/
theorem interior_eq_strictWalk {n : ℕ} (hn : 1 ≤ n) :
    interior (hull n) = strictWalk n := by
  refine Set.Subset.antisymm ?_ (interior_maximal (strictWalk_subset hn) (isOpen_strictWalk n))
  rintro ⟨x,y⟩ hp
  obtain ⟨e, he, hl, hr⟩ := interior_fst_room hp
  have hswap : (y,x) ∈ interior (hull n) := by
    apply mem_interior_iff_mem_nhds.mpr
    have H := (continuous_swap.tendsto (y,x)).eventually (mem_interior_iff_mem_nhds.mp hp)
    filter_upwards [H] with z hz
    exact hull_swap.mp hz
  obtain ⟨f, hf, hb, ht⟩ := interior_fst_room hswap
  have h₀ := ((exists_hull_on_row_iff hn (y - f)).mp ⟨x, hull_swap.mp hb⟩).1
  have h₁ := ((exists_hull_on_row_iff hn (y + f)).mp ⟨x, hull_swap.mp ht⟩).2
  refine ⟨⟨by linarith, by linarith⟩, Set.mem_iInter₂.mpr ?_⟩
  intro d hd
  have ha := (mem_hull_iff_walk_halfplanes hn (x - e) y).mp hl
  have hz := (mem_hull_iff_walk_halfplanes hn (x + e) y).mp hr
  exact ⟨(ha.2 d hd).1.trans_lt (by linarith), lt_of_lt_of_le (by linarith) (hz.2 d hd).2⟩

open MehrdadFacets in
/-- Positive radius gives a nonempty interior in the real plane. -/
public theorem hull_interior_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (interior (hull n)).Nonempty := by
  have hW : (0 : ℝ) < (MehrdadFacets.width n : ℝ) := by
    have h : n ≤ MehrdadFacets.width n := by
      have h := Finset.single_le_sum (fun d _ => Nat.zero_le (height n d)) (diagonal_mem hn)
      rw [diagonal_height] at h
      exact h
    have hp : 0 < MehrdadFacets.width n := (Nat.zero_lt_of_lt hn).trans_le h
    exact_mod_cast hp
  let y := (MehrdadFacets.width n : ℝ) / 2
  have hmem := (exists_hull_on_row_iff hn y).mpr ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨w, hw, t, ht, hu'⟩ := (mem_hull_iff_allocation hn u y).mp hu
  let a := supportLevel n - y + objective n w
  have ha : (a, y) ∈ hull n := (mem_hull_iff_allocation hn a y).mpr
    ⟨w, hw, 0, ⟨le_rfl, Nat.cast_nonneg _⟩, by simp [a]⟩
  have hb : (a + n, y) ∈ hull n := (mem_hull_iff_allocation hn _ y).mpr
    ⟨w, hw, n, ⟨Nat.cast_nonneg _, le_rfl⟩, rfl⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨(a + (n : ℝ) / 2, y), ?_⟩
  rw [interior_eq_strictWalk hn]
  refine ⟨⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩, Set.mem_iInter₂.mpr ?_⟩
  intro d hd
  have h₀ := ((mem_hull_iff_walk_halfplanes hn _ y).mp ha).2 d hd
  have h₁ := ((mem_hull_iff_walk_halfplanes hn _ y).mp hb).2 d hd
  exact ⟨by linarith [h₀.1], by linarith [h₁.2]⟩

private theorem box_mem {r : ℕ} {p q : Lattice} :
    q ∈ box r p ↔
      (p.1 - r ≤ q.1 ∧ q.1 ≤ p.1 + r) ∧ (p.2 - r ≤ q.2 ∧ q.2 ≤ p.2 + r) := by
  simp [box]

private theorem ring_transport {n : ℕ} (f : Lattice ≃ Lattice)
    (hbox : ∀ r : ℕ, ∀ p q : Lattice, f q ∈ box r (f p) ↔ q ∈ box r p)
    (hull_mem : ∀ q : Lattice, embed (f q) ∈ hull n ↔ embed q ∈ hull n) (p : Lattice) :
    (f p ∈ ring (hull n) n ↔ p ∈ ring (hull n) n) ∧
      (neighbors (hull n) n (f p)).card = (neighbors (hull n) n p).card := by
  classical
  have he (q : Lattice) :
      f q ∈ erosion (hull n) (n + 1) ↔ q ∈ erosion (hull n) (n + 1) := by
    constructor
    · intro h z hz
      exact (hull_mem z).mp (h (f z) ((hbox _ q z).mpr hz))
    · intro h z hz
      obtain ⟨z, rfl⟩ := f.surjective z
      exact (hull_mem z).mpr (h z ((hbox _ q z).mp hz))
  have hr (q : Lattice) : f q ∈ ring (hull n) n ↔ q ∈ ring (hull n) n := by
    change (embed (f q) ∈ hull n ∧ f q ∉ erosion (hull n) (n + 1)) ↔ _
    rw [hull_mem q, he q]
    rfl
  refine ⟨hr p, ?_⟩
  have hm : (neighbors (hull n) n p).map f.toEmbedding = neighbors (hull n) n (f p) := by
    ext z
    obtain ⟨q, rfl⟩ := f.surjective z
    have hmap : f q ∈ (neighbors (hull n) n p).map f.toEmbedding ↔ q ∈ neighbors (hull n) n p := by
      simp
    rw [hmap]
    simp only [neighbors, Finset.mem_filter, hbox, hr]
  rw [← hm, Finset.card_map]

private theorem swap_transport {n : ℕ} (p : Lattice) :
    (p.swap ∈ ring (hull n) n ↔ p ∈ ring (hull n) n) ∧
      (neighbors (hull n) n p.swap).card = (neighbors (hull n) n p).card := by
  apply ring_transport (Equiv.prodComm ℤ ℤ)
  · intro r p q
    simp only [Equiv.prodComm_apply, box_mem, Prod.fst_swap, Prod.snd_swap]
    exact and_comm
  · intro q
    exact hull_swap

private def reflectX (W : ℤ) : Lattice ≃ Lattice :=
  (Equiv.mk (fun p => (W - p.1, p.2)) (fun p => (W - p.1, p.2))
    (fun _ => Prod.ext (sub_sub_cancel _ _) rfl) (fun _ => Prod.ext (sub_sub_cancel _ _) rfl))

private theorem reflectX_transport {n : ℕ} (hn : 1 ≤ n) (p : Lattice) :
    let W := (MehrdadFacets.width n : ℤ)
    ((W - p.1, p.2) ∈ ring (hull n) n ↔ p ∈ ring (hull n) n) ∧
      (neighbors (hull n) n (W - p.1, p.2)).card = (neighbors (hull n) n p).card := by
  dsimp only
  apply ring_transport (reflectX (MehrdadFacets.width n))
  · intro r p q
    simp only [reflectX, Equiv.coe_fn_mk, box_mem]
    omega
  · intro q
    change (((((MehrdadFacets.width n : ℤ) - q.1 : ℤ) : ℝ), (q.2 : ℝ)) ∈ hull n ↔
      ((q.1 : ℝ), (q.2 : ℝ)) ∈ hull n)
    push_cast
    exact hull_reflect_x hn

private theorem reflectY_transport {n : ℕ} (hn : 1 ≤ n) (p : Lattice) :
    let W := (MehrdadFacets.width n : ℤ)
    ((p.1, W - p.2) ∈ ring (hull n) n ↔ p ∈ ring (hull n) n) ∧
      (neighbors (hull n) n (p.1, W - p.2)).card = (neighbors (hull n) n p).card := by
  let W := (MehrdadFacets.width n : ℤ)
  have h := swap_transport (n := n) (W - p.2, p.1)
  have h' := reflectX_transport hn p.swap
  have h'' := swap_transport (n := n) p
  exact ⟨h.1.trans (h'.1.trans h''.1), h.2.trans (h'.2.trans h''.2)⟩

/-- The lattice symmetries preserve both ring membership and the neighborhood count.
Every ring center consequently has a representative in the lower-left sector. -/
theorem sector_representative {n : ℕ} (hn : 1 ≤ n) {p : ℤ × ℤ}
    (hp : p ∈ ring (hull n) n) :
    ∃ x y : ℤ, x ≤ y ∧ 2 * y ≤ MehrdadFacets.width n ∧
      (x,y) ∈ ring (hull n) n ∧
      (neighbors (hull n) n (x,y)).card = (neighbors (hull n) n p).card := by
  let W := (MehrdadFacets.width n : ℤ)
  let u := min p.1 (W - p.1)
  let v := min p.2 (W - p.2)
  have hu : (u, p.2) ∈ ring (hull n) n ∧
      (neighbors (hull n) n (u, p.2)).card = (neighbors (hull n) n p).card := by
    rcases le_total p.1 (W - p.1) with h | h
    · rw [show u = p.1 from min_eq_left h]
      exact ⟨hp, rfl⟩
    · rw [show u = W - p.1 from min_eq_right h]
      have h' := reflectX_transport hn p
      exact ⟨h'.1.mpr hp, h'.2⟩
  have hv : (u,v) ∈ ring (hull n) n ∧
      (neighbors (hull n) n (u,v)).card = (neighbors (hull n) n p).card := by
    rcases le_total p.2 (W - p.2) with h | h
    · rw [show v = p.2 from min_eq_left h]
      exact hu
    · rw [show v = W - p.2 from min_eq_right h]
      have h' := reflectY_transport hn (u,p.2)
      exact ⟨h'.1.mpr hu.1, h'.2.trans hu.2⟩
  have h₁ : 2 * u ≤ W := by dsimp [u]; omega
  have h₂ : 2 * v ≤ W := by dsimp [v]; omega
  rcases le_total u v with h | h
  · exact ⟨u,v,h,h₂,hv.1,hv.2⟩
  · have hs := swap_transport (n := n) (u,v)
    exact ⟨v,u,h,h₁,hs.1.mpr hv.1,hs.2.trans hv.2⟩

/-- The universal large-radius count follows from the lattice hull count at the
actual left endpoint on each sector row. -/
theorem core_of_left_counts {n : ℕ} (hn : 7 ≤ n)
    (hleft : ∀ y : ℤ, MehrdadFacets.sectorStart n ≤ y → 2 * y ≤ MehrdadFacets.width n →
      2*n*n + 2*n + 1 ≤
        (hullNeighbors (hull n) n (MehrdadFacets.row n (MehrdadFacets.diagonalLevel n) y, y)).card)
    {p : ℤ × ℤ} (hp : p ∈ ring (hull n) n) :
    2*n*n + 2*n + 1 ≤ (neighbors (hull n) n p).card := by
  obtain ⟨x, y, hxy, hym, hr, hc⟩ := sector_representative (by omega : 1 ≤ n) hp
  have hd := diagonal_support (by omega : 1 ≤ n) hr.1
  have hy : MehrdadFacets.sectorStart n ≤ y := by
    unfold MehrdadFacets.diagonalLevel at hd
    unfold MehrdadFacets.sectorStart
    omega
  rw [← hc]
  exact sector_core_of_left_count hn hxy hym hr (hleft y hy hym)

end MehrdadZonotopeRows
