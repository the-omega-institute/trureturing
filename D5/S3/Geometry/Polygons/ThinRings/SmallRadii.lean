/- GID: D5/S3/Geometry/Polygons/ThinRings/SmallRadii
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/SmallRadii
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact transfer from the checked halfplanes to the real zonotope. -/

module

public import D5.S3.Geometry.Polygons.MehrdadThinRing
import all D5.S3.Geometry.Polygons.ThinRings.FacetProfiles
import all D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows
import all D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk
import all D5.S3.Geometry.Polygons.ThinRings.VertexCounts
import all D5.S3.Geometry.Polygons.ThinRings.LeftEndpoints
import all D5.S3.Geometry.Polygons.ThinRings.Finite.RowChecker
import all D5.S3.Geometry.Polygons.ThinRings.Finite.Certificate

/-! Exact transfer from the checked halfplanes to the real zonotope. -/

open scoped BigOperators

namespace MehrdadAllRadii
open MehrdadThinRing MehrdadZonotopeRows

private theorem directions_list_nodup (n : ℕ) : (MehrdadSixBases.directions n).Nodup := by
  unfold MehrdadSixBases.directions
  rw [List.nodup_flatMap]
  constructor
  · intro a _
    apply List.Nodup.filterMap _ List.nodup_range
    intro i j p hi hj
    simp only [Option.mem_def] at hi hj
    split at hi <;> split at hj <;> try contradiction
    have h := congrArg Prod.snd ((Option.some.inj hi).trans (Option.some.inj hj).symm)
    dsimp at h
    omega
  · apply (List.pairwise_iff_getElem).2
    intro i j hi hj hij
    simp only [Function.onFun, List.disjoint_left]
    intro p hp hq
    simp only [List.mem_filterMap] at hp hq
    obtain ⟨k, _, hk⟩ := hp
    obtain ⟨l, _, hl⟩ := hq
    split at hk <;> split at hl <;> try contradiction
    have h := congrArg Prod.fst ((Option.some.inj hk).trans (Option.some.inj hl).symm)
    simp at h
    omega

private theorem list_directions_toFinset (n : ℕ) :
    (MehrdadSixBases.directions n).toFinset = directions n := by
  ext ⟨a,b⟩
  rw [List.mem_toFinset, MehrdadSixBases.mem_directions, mem_directions]

private theorem list_sum_directions (n : ℕ) (f : P → ℤ) :
    ((MehrdadSixBases.directions n).map f).sum = ∑ d ∈ directions n, f d := by
  rw [← list_directions_toFinset, Finset.sum_eq_multiset_sum]
  rw [List.toFinset_val, List.dedup_eq_self.mpr (directions_list_nodup n)]
  rfl

private theorem generator_eq (n : ℕ) (d : P) :
    MehrdadSixBases.generator n d = MehrdadThinRing.capacity n d • d := by
  rfl

private theorem translation_eq (n : ℕ) :
    MehrdadSixBases.translation (MehrdadSixBases.generators n) = origin n := by
  unfold MehrdadSixBases.translation MehrdadSixBases.generators origin
  simp only [List.map_map, Function.comp_apply, generator_eq, list_sum_directions]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem finite_support_eq (n : ℕ) (u : P) :
    MehrdadSixBases.support (MehrdadSixBases.generators n) u = support n u := by
  unfold MehrdadSixBases.support support
  rw [translation_eq]
  change dot u (origin n) + _ = _
  congr 1
  unfold MehrdadSixBases.generators
  rw [List.map_map, list_sum_directions]
  apply Finset.sum_congr rfl
  intro d _
  rw [Function.comp_apply, generator_eq]
  congr 1
  simp [MehrdadSixBases.dot, dot]
  ring

theorem holds_support_iff (n : ℕ) (p u : P) :
    (MehrdadSixBases.Halfplane.mk u.1 u.2 (MehrdadSixBases.support
      (MehrdadSixBases.generators n) u)).Holds p ↔
      eval u (embed p) ≤ (support n u : ℝ) := by
  change dot u p ≤ _ ↔ _
  rw [finite_support_eq, eval_embed, Int.cast_le]

theorem normals_in_facets {n w : ℕ} {d : P} (hd : d ∈ directions n) :
    let u : P := (-d.2,d.1)
    let f (v : P) := MehrdadSixBases.Halfplane.mk v.1 v.2
      (MehrdadSixBases.support (MehrdadSixBases.generators n) v)
    f u ∈ MehrdadSixBases.facets n w ∧ f (-u) ∈ MehrdadSixBases.facets n w := by
  rcases d with ⟨a,b⟩
  have h := List.mem_toFinset.mp ((list_directions_toFinset n).symm ▸ hd)
  simp only [MehrdadSixBases.facets]
  constructor <;> apply List.mem_append_left <;>
    exact List.mem_flatMap.mpr ⟨(a,b), h, by simp [MehrdadSixBases.facetPair]⟩

theorem hull_height_match {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 6) :
    MehrdadFacets.width n = MehrdadSixBases.width n := by
  have hs : support n (0,1) = MehrdadSixBases.width n := by
    rw [← finite_support_eq]
    exact (MehrdadSixBases.axis_support_six n hn hN).2.2.2
  obtain ⟨x, hx⟩ := (exists_hull_on_row_iff hn (MehrdadFacets.width n)).mpr ⟨by positivity, le_rfl⟩
  have h1 := support_bound hx (0,1)
  have h2 := (exists_hull_on_row_iff hn (support n (0,1))).mp
    ⟨(embed (point n (endpointCoeff n (0,1)))).1, by
      have hm := endpoint_mem n (0,1)
      have he := endpoint_support n (0,1)
      have he' : (embed (point n (endpointCoeff n (0,1)))).2 = (support n (0,1) : ℝ) := by
        simpa [eval] using he
      simpa only [← he'] using hm⟩
  rw [hs] at h1 h2
  simp [eval] at h1
  exact le_antisymm (by exact_mod_cast h1) (by exact_mod_cast h2.2)

open MehrdadFacets in
private theorem facet_upward {n w : ℕ} {d : Direction} (hd : d ∈ generators n) :
    let u : P := (-(d.2 : ℤ), d.1)
    let f (v : P) := MehrdadSixBases.Halfplane.mk v.1 v.2
      (MehrdadSixBases.support (MehrdadSixBases.generators n) v)
    f u ∈ MehrdadSixBases.facets n w ∧ f (-u) ∈ MehrdadSixBases.facets n w := by
  obtain ⟨ha, hb, hc, he, hg⟩ := mem_generators.mp hd
  by_cases h : 0 ≤ d.1
  · have hm : (d.1, (d.2 : ℤ)) ∈ directions n := mem_directions.mpr
      ⟨⟨h, hb⟩, ⟨by omega, by omega⟩, Or.inr (by omega), by simpa using hg⟩
    exact normals_in_facets hm
  · have hm : (-d.1, -(d.2 : ℤ)) ∈ directions n := mem_directions.mpr
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl (by omega), by simpa using hg⟩
    simpa [Prod.fst_neg, Prod.snd_neg] using (normals_in_facets (w := w) hm).symm

open MehrdadFacets in
private theorem facet_reflected {n w : ℕ} {d : Direction} (hd : d ∈ generators n) :
    let v : P := ((d.2 : ℤ), d.1)
    (MehrdadSixBases.Halfplane.mk v.1 v.2
      (MehrdadSixBases.support (MehrdadSixBases.generators n) v)) ∈
      MehrdadSixBases.facets n w := by
  have hm : (-d.1, d.2) ∈ generators n := by
    obtain ⟨ha, hb, hc, he, hg⟩ := mem_generators.mp hd
    exact mem_generators.mpr ⟨by simpa using neg_le_neg hb, by simpa using neg_le_neg ha,
      hc, he, by simpa using hg⟩
  simpa [Prod.fst_neg, Prod.snd_neg] using (facet_upward (w := w) hm).2

open MehrdadFacets in
private theorem walk_right_support {n : ℕ} (hn : 1 ≤ n) {d : Direction} (hd : d ∈ generators n)
    {y : ℝ} (hy : prefixHeight n (cost d) ≤ y) (hy' : y ≤ throughHeight n (cost d)) :
    eval ((d.2 : ℤ), d.1) ((MehrdadFacets.width n : ℝ) - walkLine n (cost d) y, y) =
      (support n ((d.2 : ℤ), d.1) : ℝ) := by
  let v : P := ((d.2 : ℤ),d.1)
  have hwalk : (walkLine n (cost d) y,y) ∈ hull n := (left_walk_edge hn hy hy').1
  apply le_antisymm (support_bound ((hull_reflect_x hn).mpr hwalk) v)
  let A := embed (point n (endpointCoeff n v))
  have hA : (A.1,A.2) ∈ hull n := endpoint_mem n v
  have he := endpoint_support n v
  change eval v A = _ at he
  rw [← he]
  have h := support_bound ((hull_reflect_x hn).mpr hA) (-(d.2 : ℤ),d.1)
  rw [← walk_left_support hn hd hy hy'] at h
  simp [eval, v] at h ⊢
  linear_combination h

open MehrdadFacets in
/-- The six integer halfplane systems describe the same lattice sites as the
repository's normalized real Minkowski sum. -/
theorem finite_facets_match {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 6) (p : P) :
    embed p ∈ hull n ↔ MehrdadSixBases.Poly
      (MehrdadSixBases.facets n (MehrdadSixBases.width n)) p := by
  let w := MehrdadSixBases.width n
  constructor
  · intro hp h hh
    rcases List.mem_append.mp hh with hh | hh
    · obtain ⟨⟨a,b⟩, _, hab⟩ := List.mem_flatMap.mp hh
      simp only [MehrdadSixBases.facetPair, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl
      · exact (holds_support_iff n p (-b,a)).mpr (support_bound hp _)
      · exact (holds_support_iff n p (b,-a)).mpr (support_bound hp _)
    · have ha := MehrdadSixBases.axis_support_six n hn hN
      have supports (u : P) : dot u p ≤ MehrdadSixBases.support (MehrdadSixBases.generators n) u := by
        rw [finite_support_eq]
        exact_mod_cast (eval_embed u p ▸ support_bound hp u)
      rcases p with ⟨x,y⟩
      simp only [MehrdadSixBases.boundingFacets, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · simpa [dot, MehrdadSixBases.Halfplane.Holds, ha.1] using supports (-1,0)
      · simpa [dot, MehrdadSixBases.Halfplane.Holds, ha.2.2.1] using supports (1,0)
      · simpa [dot, MehrdadSixBases.Halfplane.Holds, ha.2.1] using supports (0,-1)
      · simpa [dot, MehrdadSixBases.Halfplane.Holds, ha.2.2.2] using supports (0,1)
  · intro hp
    rcases p with ⟨x,y⟩
    have hb := (MehrdadSixBases.facet_bounds hp).2
    change 0 ≤ y ∧ y ≤ w at hb
    have hy : 0 ≤ (y : ℝ) := by exact_mod_cast hb.1
    have hy' : (y : ℝ) ≤ MehrdadFacets.width n := by
      rw [hull_height_match hn hN]
      exact_mod_cast hb.2
    obtain ⟨d, hd, hd₀, hd₁⟩ := left_walk_covers hn hy hy'
    have hl := (holds_support_iff n (x,y) (-(d.2 : ℤ),d.1)).mp
      (hp _ (facet_upward hd).1)
    have hr := (holds_support_iff n (x,y) ((d.2 : ℤ),d.1)).mp
      (hp _ (facet_reflected hd))
    rw [← walk_left_support hn hd hd₀ hd₁] at hl
    rw [← walk_right_support hn hd hd₀ hd₁] at hr
    have hpos : 0 < (d.2 : ℝ) := by exact_mod_cast (mem_generators.mp hd).2.2.1
    simp [eval, embed] at hl hr
    have hx : walkLine n (cost d) y ≤ (x : ℝ) := by
      apply le_of_not_gt
      intro hx
      nlinarith only [hl, mul_pos hpos (sub_pos.mpr hx)]
    have hx' : (x : ℝ) ≤ (width n : ℝ) - walkLine n (cost d) y := by
      apply le_of_not_gt
      intro hx'
      nlinarith only [hr, mul_pos hpos (sub_pos.mpr hx')]
    have hleft : (walkLine n (cost d) y, (y : ℝ)) ∈ hull n := (left_walk_edge hn hd₀ hd₁).1
    have hright := (hull_reflect_x hn).mpr hleft
    apply (convex_hull_rows n).segment_subset hleft hright
    rw [← Prod.image_mk_segment_left, segment_eq_Icc (hx.trans hx')]
    exact ⟨(x : ℝ), ⟨hx,hx'⟩, rfl⟩

private theorem box_match (n : ℕ) (p q : P) :
    q ∈ box n p ↔ MehrdadSixBases.InBox n p q := by
  simp [box, MehrdadSixBases.InBox, MehrdadSixBases.window, MehrdadSixBases.Interval.Holds]

private theorem shell_match (n : ℕ) (p : P) :
    p ∈ ring (hull n) n ↔ MehrdadSixBases.LatticeShell (fun q => embed q ∈ hull n) n p := by
  simp only [ring, erosion, Set.mem_ofPred_eq, MehrdadSixBases.LatticeShell, box_match]

public theorem small_radius_lower {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 6) {p : ℤ × ℤ}
    (hp : p ∈ ring (hull n) n) :
    2 * n * n + 2 * n + 1 ≤ (neighbors (hull n) n p).card := by
  classical
  obtain ⟨l, hl, hcount, hmem⟩ :=
    MehrdadSixBases.six_bases_for_lattice_hull n hn hN (finite_facets_match hn hN) p
      ((shell_match n p).mp hp)
  have he : l.toFinset = neighbors (hull n) n p := by
    ext q
    simp only [List.mem_toFinset, hmem, neighbors, Finset.mem_filter, box_match, shell_match]
  rw [← he, List.toFinset_card_of_nodup hl]
  exact hcount

end MehrdadAllRadii
