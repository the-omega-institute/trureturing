/- GID: D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/ZonotopeRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Allocation and row formulas for the normalized lattice zonotope. -/

module

public import D5.S3.Geometry.Polygons.MehrdadThinRing
import all D5.S3.Geometry.Polygons.ThinRings.FacetProfiles
import all D5.S3.Geometry.Polygons.ThinRings.SectorSeparation
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Max

/-! Allocation and row formulas for the normalized lattice zonotope. -/

open scoped BigOperators Pointwise

namespace MehrdadZonotopeRows

open MehrdadThinRing

private abbrev Lattice := ℤ × ℤ

private def capacity (n : ℕ) (d : Lattice) : ℕ :=
  n / max d.1.natAbs d.2.natAbs

private def edge (n : ℕ) (d : Lattice) : Lattice := capacity n d • d

private def mins (v : Lattice) : Lattice := (min 0 v.1, min 0 v.2)

private theorem embed_add (u v : Lattice) : embed (u + v) = embed u + embed v := by
  ext <;> simp [embed]

private theorem embed_sum {ι : Type*} (s : Finset ι) (v : ι → Lattice) :
    embed (∑ i ∈ s, v i) = ∑ i ∈ s, embed (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embed]
  | insert i s hi ih => simp [Finset.sum_insert hi, embed_add, ih]

private def normalSegment (v : Lattice) : Set (ℝ × ℝ) :=
  segment ℝ (embed (-mins v)) (embed (v + -mins v))

private theorem normalSegment_eq_translate (v : Lattice) :
    normalSegment v = {embed (-mins v)} + segment ℝ 0 (embed v) := by
  ext z
  rw [Set.mem_add]
  constructor
  · intro hz
    refine ⟨embed (-mins v), rfl, z - embed (-mins v), ?_, by abel⟩
    rw [← mem_segment_translate ℝ (embed (-mins v))]
    simpa [normalSegment, embed_add, add_comm] using hz
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a = embed (-mins v) at ha
    subst a
    rw [← mem_segment_translate ℝ (embed (-mins v))] at hb
    simpa [normalSegment, embed_add, add_comm] using hb

private theorem hull_eq_sum_normal (n : ℕ) :
    hull n = ∑ d ∈ directions n, normalSegment (edge n d) := by
  classical
  have hs (s : Finset Lattice) (f : Lattice → ℝ × ℝ) :
      (∑ d ∈ s, ({f d} : Set (ℝ × ℝ))) = {∑ d ∈ s, f d} := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert d s hd ih => simp [Finset.sum_insert hd, ih]
  change {embed (-(∑ d ∈ directions n, mins (edge n d)))} +
      (∑ d ∈ directions n, segment ℝ 0 (embed (edge n d))) = _
  simp only [normalSegment_eq_translate, Finset.sum_add_distrib, hs, ← embed_sum,
    Finset.sum_neg_distrib]

private theorem mins_neg (v : Lattice) : mins (-v) = mins v - v := by
  apply Prod.ext <;> simp only [mins, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] <;>
    omega

private theorem normalSegment_neg (v : Lattice) : normalSegment (-v) = normalSegment v := by
  rw [normalSegment, normalSegment, mins_neg, segment_symm ℝ]
  congr 2 <;> abel

private theorem edge_neg (n : ℕ) (d : Lattice) : edge n (-d) = -edge n d := by
  simp [edge, capacity]

private theorem mem_directions {n : ℕ} {d : Lattice} :
    d ∈ directions n ↔ 0 ≤ d.1 ∧ d.1 ≤ (n : ℤ) ∧ -(n : ℤ) ≤ d.2 ∧ d.2 ≤ n ∧
      (0 < d.1 ∨ 0 < d.2) ∧ d.1.natAbs.Coprime d.2.natAbs := by
  simp only [directions, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

private def upward (d : Lattice) : Lattice := if d.2 < 0 then -d else d

private def rightward (d : Lattice) : Lattice := if d.1 < 0 then -d else d

private def liftUp : MehrdadFacets.Direction ↪ Lattice :=
  ⟨fun d => (d.1, d.2), by
    intro a b h
    exact Prod.ext (congrArg (fun p : Lattice => p.1) h) (Int.ofNat_inj.mp (congrArg (fun p : Lattice => p.2) h))⟩

private theorem mem_liftUp {n : ℕ} {d : Lattice} :
    d ∈ (MehrdadFacets.generators n).map liftUp ↔
      -(n : ℤ) ≤ d.1 ∧ d.1 ≤ n ∧ 0 < d.2 ∧ d.2 ≤ n ∧
        d.1.natAbs.Coprime d.2.natAbs := by
  constructor
  · intro hd
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨ha, hb, hc, he, hf⟩ := MehrdadFacets.mem_generators.mp hg
    exact ⟨ha, hb, by change 0 < (g.2 : ℤ); omega,
      by change (g.2 : ℤ) ≤ n; omega, by change g.1.natAbs.Coprime (g.2 : ℤ).natAbs; simpa using hf⟩
  · rintro ⟨ha, hb, hc, he, hf⟩
    have hnat : (d.2.toNat : ℤ) = d.2 := Int.toNat_of_nonneg hc.le
    refine Finset.mem_map.mpr ⟨(d.1, d.2.toNat), MehrdadFacets.mem_generators.mpr ?_, ?_⟩
    · refine ⟨ha, hb, ?_, ?_, ?_⟩
      · change 1 ≤ d.2.toNat
        omega
      · change d.2.toNat ≤ n
        omega
      · have heq : d.2.toNat = d.2.natAbs := by omega
        rwa [heq]
    · exact Prod.ext rfl hnat

private theorem horizontal_of_zero {n : ℕ} {d : Lattice} (hd : d ∈ directions n)
    (hz : d.2 = 0) : d = (1, 0) := by
  obtain ⟨ha, _, _, _, _, hg⟩ := mem_directions.mp hd
  have h : d.1.natAbs = 1 := by simpa [hz] using hg
  exact Prod.ext (by omega) hz

private theorem sum_upward (n : ℕ) (hn : 1 ≤ n) :
    hull n = normalSegment (edge n (1, 0)) +
      ∑ d ∈ MehrdadFacets.generators n, normalSegment (edge n (liftUp d)) := by
  classical
  let s := (MehrdadFacets.generators n).map liftUp
  have hh : (1, 0) ∉ s := fun h => (mem_liftUp.mp h).2.2.1.false
  rw [hull_eq_sum_normal]
  calc
    _ = ∑ d ∈ insert (1, 0) s, normalSegment (edge n d) := by
      refine Finset.sum_nbij' upward rightward ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨ha, hb, hc, he, hf, hg⟩ := mem_directions.mp hd
        rw [Finset.mem_insert]
        by_cases h : d.2 = 0
        · left
          rw [horizontal_of_zero hd h]
          rfl
        right
        unfold upward
        split
        · change -d ∈ (MehrdadFacets.generators n).map liftUp
          rw [mem_liftUp]
          simp only [Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg]
          exact ⟨by omega, by omega, by omega, by omega, hg⟩
        · exact mem_liftUp.mpr ⟨by omega, hb, by omega, he, hg⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · change (1, 0) ∈ directions n
          apply mem_directions.mpr
          exact ⟨by decide, by omega, by omega, by omega, Or.inl (by decide), by decide⟩
        · obtain ⟨ha, hb, hc, he, hg⟩ := mem_liftUp.mp hd
          unfold rightward
          split
          · simp only [mem_directions, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg]
            exact ⟨by omega, by omega, by omega, by omega, Or.inl (by omega), hg⟩
          · exact mem_directions.mpr ⟨by omega, hb, by omega, he, Or.inr hc, hg⟩
      · intro d hd
        obtain ⟨ha, _, _, _, hf, _⟩ := mem_directions.mp hd
        unfold upward rightward
        split
        · have : 0 < d.1 := hf.resolve_right (by omega)
          rw [ite_eq_left (show (-d).1 < 0 by simpa only [Prod.fst_neg] using neg_neg_of_pos this), neg_neg]
        · exact ite_eq_right (not_lt.mpr ha)
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · rfl
        · have hc := (mem_liftUp.mp hd).2.2.1
          unfold upward rightward
          split
          · rw [ite_eq_left (show (-d).2 < 0 by simpa only [Prod.snd_neg] using neg_neg_of_pos hc), neg_neg]
          · exact ite_eq_right (not_lt.mpr hc.le)
      · intro d _
        unfold upward
        split
        · rw [edge_neg, normalSegment_neg]
        · rfl
    _ = _ := by rw [Finset.sum_insert hh, Finset.sum_map]

noncomputable def leftShift (n : ℕ) : ℝ :=
  ∑ d ∈ MehrdadFacets.generators n, -min 0 (embed (edge n (liftUp d))).1

private theorem edge_horizontal (n : ℕ) :
    normalSegment (edge n (1, 0)) = {p | p.1 ∈ Set.Icc 0 (n : ℝ) ∧ p.2 = 0} := by
  have he : edge n (1, 0) = ((n : ℤ), 0) := by ext <;> simp [edge, capacity]
  rw [he]
  have hm : mins ((n : ℤ), 0) = 0 := by ext <;> simp [mins]
  rw [normalSegment, hm]
  simp only [neg_zero, add_zero]
  have h₀ : embed 0 = (0, 0) := by ext <;> simp [embed]
  rw [h₀, show embed ((n : ℤ), 0) = ((n : ℝ), 0) by simp [embed],
    ← Prod.image_mk_segment_left, segment_eq_Icc (Nat.cast_nonneg n)]
  ext ⟨x, y⟩
  simp [Set.mem_image]
  aesop

private theorem edge_coordinates (n : ℕ) (d : MehrdadFacets.Direction)
    (hd : d ∈ MehrdadFacets.generators n) :
    (embed (edge n (liftUp d))).2 = MehrdadFacets.height n d ∧
    (embed (edge n (liftUp d))).1 =
      (MehrdadFacets.cost d - 1) * MehrdadFacets.height n d := by
  have hb : (0 : ℝ) < d.2 := by exact_mod_cast (MehrdadFacets.mem_generators.mp hd).2.2.1
  let m : ℕ := n / max d.1.natAbs d.2
  have hheight : (MehrdadFacets.height n d : ℝ) = (m : ℝ) * (d.2 : ℝ) := by
    exact Nat.cast_mul _ _
  rw [hheight]
  refine ⟨?_, ?_⟩
  · change (((m : ℤ) * (d.2 : ℤ) : ℤ) : ℝ) = _
    norm_cast
  · change (((m : ℤ) * d.1 : ℤ) : ℝ) = _
    rw [Int.cast_mul, Int.cast_natCast]
    unfold MehrdadFacets.cost
    field_simp [hb.ne']
    ring

private theorem segment_coordinate {n : ℕ} {d : MehrdadFacets.Direction}
    (hd : d ∈ MehrdadFacets.generators n) (p : ℝ × ℝ) :
    p ∈ normalSegment (edge n (liftUp d)) ↔
      p.2 ∈ Set.Icc 0 (MehrdadFacets.height n d : ℝ) ∧
      p.1 = -min 0 (embed (edge n (liftUp d))).1 +
        (MehrdadFacets.cost d - 1) * p.2 := by
  obtain ⟨hy, hx⟩ := edge_coordinates n d hd
  let v := edge n (liftUp d)
  change (embed v).2 = _ at hy
  change (embed v).1 = _ at hx
  change p ∈ normalSegment v ↔ p.2 ∈ Set.Icc 0 (MehrdadFacets.height n d : ℝ) ∧
    p.1 = -min 0 (embed v).1 + (MehrdadFacets.cost d - 1) * p.2
  have hnonneg : (0 : ℝ) ≤ MehrdadFacets.height n d := Nat.cast_nonneg _
  have hv₂ : 0 ≤ v.2 := by
    have h : (0 : ℝ) ≤ (v.2 : ℝ) := by
      change 0 ≤ (embed v).2
      rwa [hy]
    exact_mod_cast h
  have hm₁ : (embed (-mins v)).1 = -min 0 (embed v).1 := by
    simp [embed, mins, Int.cast_min]
  have hm₂ : (embed (-mins v)).2 = 0 := by simp [embed, mins, min_eq_left hv₂]
  rw [normalSegment, segment_eq_image']
  simp only [Set.mem_image, embed_add, add_sub_cancel_right]
  have param (t : ℝ) : embed (-mins v) + t • embed v =
      (-min 0 (embed v).1 + (MehrdadFacets.cost d - 1) *
        (t * MehrdadFacets.height n d), t * MehrdadFacets.height n d) := by
    apply Prod.ext
    · change (embed (-mins v)).1 + t * (embed v).1 = _
      rw [hm₁]
      exact congrArg (fun z : ℝ => -min 0 (embed v).1 + z)
        (by rw [hx]; ring)
    · change (embed (-mins v)).2 + t * (embed v).2 = _
      rw [hm₂, hy, zero_add]
  simp only [param]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨mul_nonneg ht.1 hnonneg, ?_⟩, rfl⟩
    simpa using mul_le_mul_of_nonneg_right ht.2 hnonneg
  · rintro ⟨hp, hpx⟩
    by_cases hz : (MehrdadFacets.height n d : ℝ) = 0
    · have hp₂ : p.2 = 0 := le_antisymm (hp.2.trans_eq hz) hp.1
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext ?_ ?_⟩
      · simpa [hp₂] using hpx.symm
      · simp [hp₂]
    · have hh := lt_of_le_of_ne hnonneg (Ne.symm hz)
      let t := p.2 / (MehrdadFacets.height n d : ℝ)
      have ht : t * MehrdadFacets.height n d = p.2 := div_mul_cancel₀ _ hz
      refine ⟨t, ⟨div_nonneg hp.1 hh.le, (div_le_one hh).mpr hp.2⟩, Prod.ext ?_ ht⟩
      change -min 0 (embed v).1 + (MehrdadFacets.cost d - 1) *
        (t * MehrdadFacets.height n d) = p.1
      rw [ht, ← hpx]

/-- The affine term in the left boundary before evaluating its diagonal level. -/
noncomputable def supportLevel (n : ℕ) : ℝ :=
  leftShift n + ∑ d ∈ MehrdadFacets.generators n,
    MehrdadFacets.cost d * (MehrdadFacets.base n d : ℝ)

private theorem horizontal_sum {n : ℕ} {y : ℝ} {w : MehrdadFacets.Direction → ℝ}
    (hw : MehrdadFacets.Feasible n y w) :
    (∑ d ∈ MehrdadFacets.generators n,
      (-min 0 (embed (edge n (liftUp d))).1 + (MehrdadFacets.cost d - 1) * w d)) =
      supportLevel n - y + MehrdadFacets.objective n w := by
  unfold supportLevel leftShift MehrdadFacets.objective
  simp only [sub_mul, mul_sub, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw.2]
  ring

/-- Exact coefficient representation of the rows of the original normalized hull. -/
theorem mem_hull_iff_allocation {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    (x, y) ∈ hull n ↔
      ∃ w : MehrdadFacets.Direction → ℝ, MehrdadFacets.Feasible n y w ∧
        ∃ t ∈ Set.Icc 0 (n : ℝ),
          x = supportLevel n - y + MehrdadFacets.objective n w + t := by
  rw [sum_upward n hn, edge_horizontal n, Set.mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨g, hg, hgb⟩ := (Set.mem_finsetSum _ _ _).mp hb
    let w : MehrdadFacets.Direction → ℝ := fun d => (g d).2
    have hpoint (d) (hd : d ∈ MehrdadFacets.generators n) :=
      (segment_coordinate hd (g d)).mp (hg hd)
    have hsum : ∑ d ∈ MehrdadFacets.generators n, g d = b := hgb
    have hw : MehrdadFacets.Feasible n y w := by
      refine ⟨fun d hd => (hpoint d hd).1, ?_⟩
      have h := congrArg (fun p : ℝ × ℝ => p.2) hsum
      change a.1 ∈ Set.Icc 0 (n : ℝ) ∧ a.2 = 0 at ha
      simp only [Prod.snd_sum] at h
      have hby : b.2 = y := by
        have he := congrArg (fun p : ℝ × ℝ => p.2) hab
        simpa only [Prod.snd_add, ha.2, zero_add] using he
      exact h.trans hby
    refine ⟨w, hw, a.1, ha.1, ?_⟩
    have hx := congrArg (fun p : ℝ × ℝ => p.1) hab
    have hb₁ := congrArg (fun p : ℝ × ℝ => p.1) hsum
    simp only [Prod.fst_add] at hx
    simp only [Prod.fst_sum] at hb₁
    have he := Finset.sum_congr (s₁ := MehrdadFacets.generators n) rfl
      (fun d hd => (hpoint d hd).2)
    rw [← hb₁, he, horizontal_sum hw] at hx
    linarith
  · rintro ⟨w, hw, t, ht, hx⟩
    let g : MehrdadFacets.Direction → ℝ × ℝ := fun d =>
      (-min 0 (embed (edge n (liftUp d))).1 + (MehrdadFacets.cost d - 1) * w d, w d)
    refine ⟨(t, 0), ⟨ht, rfl⟩, (∑ d ∈ MehrdadFacets.generators n, g d),
      (Set.mem_finsetSum _ _ _).mpr ⟨g, fun hd => (segment_coordinate hd _).mpr ⟨hw.1 _ hd, rfl⟩, rfl⟩,
      Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.fst_sum, g]
      rw [horizontal_sum hw, hx]
      ring
    · simpa only [Prod.snd_add, Prod.snd_sum, g, zero_add] using hw.2

private theorem feasible_bounds {n : ℕ} {y : ℝ} {w : MehrdadFacets.Direction → ℝ}
    (hw : MehrdadFacets.Feasible n y w) : 0 ≤ y ∧ y ≤ MehrdadFacets.width n := by
  rw [← hw.2, MehrdadFacets.width, Nat.cast_sum]
  exact ⟨Finset.sum_nonneg fun d hd => (hw.1 d hd).1,
    Finset.sum_le_sum fun d hd => (hw.1 d hd).2⟩

private theorem feasible_exists {n : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hy' : y ≤ MehrdadFacets.width n) : ∃ w, MehrdadFacets.Feasible n y w := by
  by_cases hW : (MehrdadFacets.width n : ℝ) = 0
  · have he : y = 0 := by linarith
    exact ⟨fun _ => 0, fun d _ => ⟨le_rfl, Nat.cast_nonneg _⟩, by simp [he]⟩
  · have hpos : 0 < (MehrdadFacets.width n : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hW)
    let t := y / MehrdadFacets.width n
    refine ⟨fun d => t * MehrdadFacets.height n d, ?_, ?_⟩
    · intro d _
      have ht : t ≤ 1 := (div_le_one hpos).mpr hy'
      refine ⟨mul_nonneg (div_nonneg hy hpos.le) (Nat.cast_nonneg _), ?_⟩
      simpa using mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (MehrdadFacets.height n d))
    · change (∑ d ∈ MehrdadFacets.generators n, t * (MehrdadFacets.height n d : ℝ)) = y
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      exact div_mul_cancel₀ _ hW

/-- The hull projects onto the full interval of heights used in the scalar model. -/
theorem exists_hull_on_row_iff {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    (∃ x : ℝ, (x, y) ∈ hull n) ↔ y ∈ Set.Icc 0 (MehrdadFacets.width n : ℝ) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw, _⟩ := (mem_hull_iff_allocation hn x y).mp hx
    exact feasible_bounds hw
  · intro hy
    obtain ⟨w, hw⟩ := feasible_exists hy.1 hy.2
    exact ⟨_, (mem_hull_iff_allocation hn _ y).mpr
      ⟨w, hw, 0, ⟨le_rfl, Nat.cast_nonneg _⟩, rfl⟩⟩

theorem convex_hull_rows (n : ℕ) : Convex ℝ (hull n) := by
  rw [hull_eq_sum_normal]
  exact convex_sum _ fun d _ => convex_segment _ _

theorem compact_hull_rows (n : ℕ) : IsCompact (hull n) := by
  rw [hull_eq_sum_normal]
  induction directions n using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompact_singleton
  | insert d ds hd ih =>
    rw [Finset.sum_insert hd]
    have hs : IsCompact (normalSegment (edge n d)) := by
      rw [normalSegment, segment_eq_image']
      exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
    exact hs.add ih

private theorem min_hull_row {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (MehrdadFacets.width n : ℝ)) :
    ∃ x : ℝ, (x, y) ∈ hull n ∧ ∀ u : ℝ, (u, y) ∈ hull n → x ≤ u := by
  let s : Set (ℝ × ℝ) := hull n ∩ {p | p.2 = y}
  have hs : IsCompact s := (compact_hull_rows n).inter_right
    (isClosed_eq continuous_snd continuous_const)
  obtain ⟨x, hx⟩ := (exists_hull_on_row_iff hn y).mpr hy
  obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn ⟨(x,y), hx, rfl⟩ continuous_fst.continuousOn
  have hpy : p.2 = y := hp.2
  refine ⟨p.1, ?_, fun u hu => hmin (show (u, y) ∈ s from ⟨hu, rfl⟩)⟩
  simpa only [← hpy, Prod.mk.eta] using hp.1

/-- The scalar infimum is attained at the actual left endpoint of each real hull row. -/
theorem left_boundary {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc 0 (MehrdadFacets.width n : ℝ)) :
    let x := supportLevel n - y + MehrdadFacets.excess n y
    (x, y) ∈ hull n ∧ ∀ u : ℝ, (u, y) ∈ hull n → x ≤ u := by
  obtain ⟨x, hx, hmin⟩ := min_hull_row hn hy
  obtain ⟨w, hw, t, ht, he⟩ := (mem_hull_iff_allocation hn x y).mp hx
  have h₀ (v : MehrdadFacets.Direction → ℝ) (hv : MehrdadFacets.Feasible n y v) :
      (supportLevel n - y + MehrdadFacets.objective n v, y) ∈ hull n := by
    apply (mem_hull_iff_allocation hn _ y).mpr
    exact ⟨v, hv, 0, ⟨le_rfl, Nat.cast_nonneg _⟩, by simp⟩
  have hval : IsLeast (MehrdadFacets.values n y) (MehrdadFacets.objective n w) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro e ⟨v, hv, rfl⟩
    have hh := hmin _ (h₀ v hv)
    linarith [ht.1]
  have hexc : MehrdadFacets.excess n y = MehrdadFacets.objective n w := hval.csInf_eq
  dsimp only
  rw [hexc]
  exact ⟨h₀ w hw, fun u hu => by linarith [hmin _ hu, ht.1]⟩

private def swapDirection (d : Lattice) : Lattice :=
  if d.2 < 0 then -d.swap else d.swap

private theorem swapDirection_mem {n : ℕ} {d : Lattice} (hd : d ∈ directions n) :
    swapDirection d ∈ directions n := by
  obtain ⟨ha, hb, hc, he, hf, hg⟩ := mem_directions.mp hd
  apply mem_directions.mpr
  unfold swapDirection
  split
  · simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_swap, Prod.snd_swap, Int.natAbs_neg]
    exact ⟨by omega, by omega, by omega, by omega, Or.inl (by omega), hg.symm⟩
  · simp only [Prod.fst_swap, Prod.snd_swap]
    exact ⟨by omega, he, by omega, hb, hf.symm, hg.symm⟩

private theorem swapDirection_twice {n : ℕ} {d : Lattice} (hd : d ∈ directions n) :
    swapDirection (swapDirection d) = d := by
  obtain ⟨ha, _, _, _, hf, _⟩ := mem_directions.mp hd
  unfold swapDirection
  split
  · have hp : 0 < d.1 := hf.resolve_right (by omega)
    rw [ite_eq_left (show (-d.swap).2 < 0 by simpa using neg_neg_of_pos hp)]
    simp
  · rw [ite_eq_right (show ¬d.swap.2 < 0 from not_lt.mpr ha)]
    simp

private theorem edge_swap (n : ℕ) (d : Lattice) : edge n d.swap = (edge n d).swap := by
  have hc : capacity n d.swap = capacity n d := by simp [capacity, max_comm]
  unfold edge
  rw [hc]
  rfl

private theorem normalSegment_swap (v : Lattice) :
    (LinearEquiv.prodComm ℝ ℝ ℝ) '' normalSegment v = normalSegment v.swap := by
  let f := (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
  change f '' normalSegment v = _
  rw [normalSegment, normalSegment, image_segment]
  rfl

/-- Coordinate exchange preserves the normalized hull. -/
public theorem hull_swap {n : ℕ} {x y : ℝ} : (y, x) ∈ hull n ↔ (x, y) ∈ hull n := by
  classical
  let f := LinearEquiv.prodComm ℝ ℝ ℝ
  have he : f '' hull n = hull n := by
    rw [hull_eq_sum_normal]
    change f.toLinearMap.toAddMonoidHom '' (∑ d ∈ directions n, normalSegment (edge n d)) = _
    rw [Set.image_finsetSum]
    have ht (d : Lattice) :
        f.toLinearMap.toAddMonoidHom '' normalSegment (edge n d) =
          normalSegment (edge n (swapDirection d)) := by
      change (LinearEquiv.prodComm ℝ ℝ ℝ) '' normalSegment (edge n d) = _
      rw [normalSegment_swap, ← edge_swap]
      unfold swapDirection
      split
      · rw [edge_neg, normalSegment_neg]
      · rfl
    simp_rw [ht]
    exact Finset.sum_nbij' swapDirection swapDirection (fun _ => swapDirection_mem)
      (fun _ => swapDirection_mem) (fun _ => swapDirection_twice)
      (fun _ => swapDirection_twice) (fun _ _ => rfl)
  constructor
  · intro h
    rw [← he]
    exact ⟨(y,x), h, rfl⟩
  · intro h
    rw [← he]
    exact ⟨(x,y), h, rfl⟩

private theorem allocation_term_nonneg {n : ℕ} {d : MehrdadFacets.Direction}
    (hd : d ∈ MehrdadFacets.generators n) {w : ℝ}
    (hw : w ∈ Set.Icc 0 (MehrdadFacets.height n d : ℝ)) :
    0 ≤ MehrdadFacets.cost d * (w - MehrdadFacets.base n d) := by
  have hb : (0 : ℝ) < d.2 := by exact_mod_cast (MehrdadFacets.mem_generators.mp hd).2.2.1
  by_cases hs : MehrdadFacets.southwest d
  · have h : (d.1 : ℝ) + d.2 ≤ 0 := by exact_mod_cast
      (show d.1 + (d.2 : ℤ) ≤ 0 from le_of_lt hs)
    rw [MehrdadFacets.base, ite_eq_left hs]
    exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hb.le) (sub_nonpos.mpr hw.2)
  · have h : 0 ≤ (d.1 : ℝ) + d.2 := by
      exact_mod_cast (show 0 ≤ d.1 + (d.2 : ℤ) from le_of_not_gt hs)
    simpa [MehrdadFacets.base, MehrdadFacets.cost, hs] using mul_nonneg (div_nonneg h hb.le) hw.1

/-- The southwest diagonal support inequality in the original hull. -/
theorem support_le {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hp : (x,y) ∈ hull n) :
    supportLevel n ≤ x + y := by
  obtain ⟨w, hw, t, ht, rfl⟩ := (mem_hull_iff_allocation hn x y).mp hp
  have h := Finset.sum_nonneg (s := MehrdadFacets.generators n)
    (fun d hd => allocation_term_nonneg hd (hw.1 d hd))
  change 0 ≤ MehrdadFacets.objective n w at h
  linarith [ht.1]

private def diagonal : MehrdadFacets.Direction := (-1, 1)

private theorem diagonal_mem {n : ℕ} (hn : 1 ≤ n) :
    diagonal ∈ MehrdadFacets.generators n := by
  exact MehrdadFacets.mem_generators.mpr
    ⟨by dsimp [diagonal]; omega, by dsimp [diagonal]; omega, le_rfl, hn, by decide⟩

private theorem tangent_iff {n : ℕ} {d : MehrdadFacets.Direction}
    (hd : d ∈ MehrdadFacets.generators n) :
    MehrdadFacets.cost d = 0 ↔ d = diagonal := by
  have hb : (0 : ℝ) < d.2 := by exact_mod_cast (MehrdadFacets.mem_generators.mp hd).2.2.1
  constructor
  · intro hz
    have hsum : (d.1 : ℝ) + d.2 = 0 := (div_eq_zero_iff.mp hz).resolve_right hb.ne'
    have hi : d.1 + (d.2 : ℤ) = 0 := by exact_mod_cast hsum
    have hnat : d.1.natAbs = d.2 := by omega
    have hc := (MehrdadFacets.mem_generators.mp hd).2.2.2.2
    rw [hnat] at hc
    have h₁ : d.2 = 1 := by simpa [Nat.Coprime] using hc
    exact Prod.ext (by dsimp [diagonal]; omega) h₁
  · rintro rfl
    norm_num [MehrdadFacets.cost, diagonal]

private theorem diagonal_height (n : ℕ) : MehrdadFacets.height n diagonal = n := by
  simp [MehrdadFacets.height, diagonal]

private theorem diagonal_base (n : ℕ) : MehrdadFacets.base n diagonal = 0 := by
  norm_num [MehrdadFacets.base, MehrdadFacets.southwest, diagonal]

/-- Equality in the southwest support inequality holds along exactly one segment. -/
theorem mem_southwest_facet_iff {n : ℕ} (hn : 1 ≤ n) {y : ℝ} :
    (supportLevel n - y, y) ∈ hull n ↔
      y ∈ Set.Icc (MehrdadFacets.corner n : ℝ) (MehrdadFacets.corner n + (n : ℝ)) := by
  classical
  have hsumBase : (∑ d ∈ MehrdadFacets.generators n, (MehrdadFacets.base n d : ℝ)) =
      MehrdadFacets.corner n := by simp [MehrdadFacets.corner, Nat.cast_sum]
  constructor
  · intro hp
    obtain ⟨w, hw, t, ht, he⟩ := (mem_hull_iff_allocation hn _ y).mp hp
    have hterm (d) (hd : d ∈ MehrdadFacets.generators n) :=
      allocation_term_nonneg hd (hw.1 d hd)
    have hobj : MehrdadFacets.objective n w = 0 := by
      have hb := Finset.sum_nonneg hterm
      change 0 ≤ MehrdadFacets.objective n w at hb
      linarith [ht.1]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hobj
    have hdif : (∑ d ∈ MehrdadFacets.generators n, (w d - MehrdadFacets.base n d)) = w diagonal := by
      rw [Finset.sum_eq_single diagonal]
      · simp [diagonal_base]
      · intro d hd hne
        exact (mul_eq_zero.mp (hz d hd)).resolve_left (fun hc => hne ((tangent_iff hd).mp hc))
      · intro h
        exact (h (diagonal_mem hn)).elim
    rw [Finset.sum_sub_distrib, hw.2, hsumBase] at hdif
    have hd := hw.1 diagonal (diagonal_mem hn)
    rw [diagonal_height] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  · intro hy
    let w : MehrdadFacets.Direction → ℝ := fun d =>
      (MehrdadFacets.base n d : ℝ) + if d = diagonal then y - MehrdadFacets.corner n else 0
    have hw : MehrdadFacets.Feasible n y w := by
      refine ⟨?_, ?_⟩
      · intro d hd
        by_cases he : d = diagonal
        · subst d
          simp only [w, diagonal_base, Nat.cast_zero, ite_true, zero_add, diagonal_height]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · simpa [w, he, MehrdadFacets.base] using
            (show (if MehrdadFacets.southwest d then (MehrdadFacets.height n d : ℝ) else 0) ∈
              Set.Icc 0 (MehrdadFacets.height n d : ℝ) from by
              split
              · exact ⟨Nat.cast_nonneg _, le_rfl⟩
              · exact ⟨le_rfl, Nat.cast_nonneg _⟩)
      · simp [w, Finset.sum_add_distrib, diagonal_mem hn, hsumBase]
    have hc := (tangent_iff (diagonal_mem hn)).mpr rfl
    have hobj : MehrdadFacets.objective n w = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      by_cases he : d = diagonal
      · subst d
        simp [hc]
      · simp [w, he]
    exact (mem_hull_iff_allocation hn _ y).mpr
      ⟨w, hw, 0, ⟨le_rfl, Nat.cast_nonneg _⟩, by simp [hobj]⟩

theorem supportLevel_eq {n : ℕ} (hn : 1 ≤ n) :
    supportLevel n = (MehrdadFacets.diagonalLevel n : ℝ) := by
  let a := (MehrdadFacets.corner n : ℝ)
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h₁ : (supportLevel n - a, a) ∈ hull n :=
    (mem_southwest_facet_iff hn).mpr ⟨le_rfl, by change a ≤ a + n; linarith⟩
  have h₂ : (supportLevel n - (a + n), a + n) ∈ hull n :=
    (mem_southwest_facet_iff hn).mpr ⟨by change a ≤ a + n; linarith, le_rfl⟩
  have hs₁ := (mem_southwest_facet_iff hn (y := supportLevel n - a)).mp
    (by simpa only [sub_sub_cancel] using hull_swap.mpr h₁)
  have hs₂ := (mem_southwest_facet_iff hn (y := supportLevel n - (a + n))).mp
    (by simpa only [sub_sub_cancel] using hull_swap.mpr h₂)
  simp only [MehrdadFacets.diagonalLevel, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  change supportLevel n = 2 * a + n
  change supportLevel n - a ∈ Set.Icc a (a + n) at hs₁
  change supportLevel n - (a + n) ∈ Set.Icc a (a + n) at hs₂
  linarith [hs₁.2, hs₂.1]

private def mirror (d : MehrdadFacets.Direction) : MehrdadFacets.Direction := (-d.1, d.2)

private theorem mirror_mem {n : ℕ} {d : MehrdadFacets.Direction}
    (hd : d ∈ MehrdadFacets.generators n) : mirror d ∈ MehrdadFacets.generators n := by
  obtain ⟨ha, hb, hc, he, hf⟩ := MehrdadFacets.mem_generators.mp hd
  apply MehrdadFacets.mem_generators.mpr
  exact ⟨by dsimp [mirror]; omega, by dsimp [mirror]; omega, hc, he, by simpa [mirror]⟩

private theorem mirror_sum (n : ℕ) (f : MehrdadFacets.Direction → ℝ) :
    (∑ d ∈ MehrdadFacets.generators n, f (mirror d)) =
      ∑ d ∈ MehrdadFacets.generators n, f d := by
  refine Finset.sum_nbij' mirror mirror (fun _ => mirror_mem) (fun _ => mirror_mem)
    (fun _ _ => by simp [mirror]) (fun _ _ => by simp [mirror]) (fun _ _ => rfl)

private theorem mirror_slope {n : ℕ} {d : MehrdadFacets.Direction}
    (hd : d ∈ MehrdadFacets.generators n) :
    MehrdadFacets.cost (mirror d) - 1 = -(MehrdadFacets.cost d - 1) := by
  have hp : (0 : ℝ) < d.2 := by exact_mod_cast (MehrdadFacets.mem_generators.mp hd).2.2.1
  simp only [MehrdadFacets.cost, mirror, Int.cast_neg]
  field_simp [hp.ne']
  ring

private theorem horizontal_allocation_reflect {n : ℕ} {y : ℝ}
    {w : MehrdadFacets.Direction → ℝ} (hw : MehrdadFacets.Feasible n y w) :
    MehrdadFacets.Feasible n y (fun d => w (mirror d)) ∧
      (supportLevel n - y + MehrdadFacets.objective n (fun d => w (mirror d))) =
      2 * leftShift n - (supportLevel n - y + MehrdadFacets.objective n w) := by
  have hfeas : MehrdadFacets.Feasible n y (fun d => w (mirror d)) := by
    refine ⟨?_, (mirror_sum n w).trans hw.2⟩
    intro d hd
    simpa [MehrdadFacets.height, mirror] using hw.1 (mirror d) (mirror_mem hd)
  refine ⟨hfeas, ?_⟩
  rw [← horizontal_sum hfeas, ← horizontal_sum hw]
  simp only [Finset.sum_add_distrib]
  have hsum := mirror_sum n (fun d => (MehrdadFacets.cost d - 1) * w (mirror d))
  have hneg :
      (∑ d ∈ MehrdadFacets.generators n,
        (MehrdadFacets.cost (mirror d) - 1) * w (mirror (mirror d))) =
      -(∑ d ∈ MehrdadFacets.generators n, (MehrdadFacets.cost d - 1) * w d) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [mirror_slope hd]
    simp [mirror]
    ring
  rw [hneg] at hsum
  unfold leftShift
  linarith

private noncomputable def horizontalWidth (n : ℕ) : ℝ := 2 * leftShift n + n

private theorem hull_horizontal_reflect {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hp : (x,y) ∈ hull n) : (horizontalWidth n - x, y) ∈ hull n := by
  obtain ⟨w, hw, t, ht, hx⟩ := (mem_hull_iff_allocation hn x y).mp hp
  obtain ⟨hfeas, hsum⟩ := horizontal_allocation_reflect hw
  exact (mem_hull_iff_allocation hn _ y).mpr
    ⟨_, hfeas, n - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      by unfold horizontalWidth; linarith⟩

private theorem horizontalWidth_eq {n : ℕ} (hn : 1 ≤ n) :
    horizontalWidth n = MehrdadFacets.width n := by
  have hX : ∃ y, (0, y) ∈ hull n := by
    obtain ⟨x, hx⟩ := (exists_hull_on_row_iff hn 0).mpr ⟨le_rfl, Nat.cast_nonneg _⟩
    exact ⟨x, hull_swap.mpr hx⟩
  obtain ⟨y, hy⟩ := hX
  have hupper : horizontalWidth n ≤ MehrdadFacets.width n :=
    ((exists_hull_on_row_iff hn _).mp ⟨y, hull_swap.mpr
      (by simpa using hull_horizontal_reflect hn hy)⟩).2
  have hnonneg (a b : ℝ) (h : (a,b) ∈ hull n) : 0 ≤ a :=
    ((exists_hull_on_row_iff hn _).mp ⟨b, hull_swap.mpr h⟩).1
  obtain ⟨x, hx⟩ := (exists_hull_on_row_iff hn (MehrdadFacets.width n)).mpr
    ⟨Nat.cast_nonneg _, le_rfl⟩
  have hlower := hnonneg _ _ (hull_horizontal_reflect hn (hull_swap.mpr hx))
  exact le_antisymm hupper (sub_nonneg.mp hlower)

/-- Reflection in the vertical midline preserves the normalized hull. -/
theorem hull_reflect_x {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} :
    ((MehrdadFacets.width n : ℝ) - x, y) ∈ hull n ↔ (x,y) ∈ hull n := by
  rw [← horizontalWidth_eq hn]
  exact ⟨fun h => by simpa only [sub_sub_cancel] using hull_horizontal_reflect hn h,
    hull_horizontal_reflect hn⟩

/-- The two endpoints of an actual real hull row. -/
theorem mem_hull_real_row {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hy : y ∈ Set.Icc 0 (MehrdadFacets.width n : ℝ)) :
    let l := (MehrdadFacets.diagonalLevel n : ℝ) - y + MehrdadFacets.excess n y
    (x,y) ∈ hull n ↔ l ≤ x ∧ x ≤ (MehrdadFacets.width n : ℝ) - l := by
  obtain ⟨hmem, hleft⟩ := left_boundary hn hy
  rw [supportLevel_eq hn] at hmem hleft
  dsimp only
  constructor
  · intro hx
    refine ⟨hleft _ hx, ?_⟩
    have h := hleft _ ((hull_reflect_x hn).mpr hx)
    linarith
  · rintro ⟨hl, hr⟩
    apply (convex_hull_rows n).segment_subset hmem ((hull_reflect_x hn).mpr hmem)
    rw [← Prod.image_mk_segment_left, segment_eq_Icc (hl.trans hr)]
    exact ⟨x, ⟨hl, hr⟩, rfl⟩

/-- The scalar facet worker's integer endpoint is the actual hull row endpoint. -/
theorem mem_hull_lattice_row {n : ℕ} (hn : 1 ≤ n) {x y : ℤ}
    (hy : 0 ≤ y) (hy' : y ≤ MehrdadFacets.width n) :
    let L := MehrdadFacets.row n (MehrdadFacets.diagonalLevel n) y
    embed (x,y) ∈ hull n ↔ L ≤ x ∧ x ≤ (MehrdadFacets.width n : ℤ) - L := by
  have h := mem_hull_real_row (x := x) (y := y) hn
    ⟨by exact_mod_cast hy, by exact_mod_cast hy'⟩
  let l := (MehrdadFacets.diagonalLevel n : ℝ) - y + MehrdadFacets.excess n y
  have hc : ⌈l⌉ = MehrdadFacets.row n (MehrdadFacets.diagonalLevel n) y := by
    unfold l MehrdadFacets.row
    rw [add_comm, ← Int.cast_sub, Int.ceil_add_intCast]
    omega
  have hf (z : ℤ) : l ≤ (z : ℝ) ↔
      MehrdadFacets.row n (MehrdadFacets.diagonalLevel n) y ≤ z := by
    rw [← hc, Int.ceil_le]
  change ((x : ℝ),(y : ℝ)) ∈ hull n ↔ _
  change ((x : ℝ),(y : ℝ)) ∈ hull n ↔ l ≤ (x : ℝ) ∧ (x : ℝ) ≤ (MehrdadFacets.width n : ℝ) - l at h
  rw [h, hf x]
  have hr : (x : ℝ) ≤ (MehrdadFacets.width n : ℝ) - l ↔
      l ≤ (((MehrdadFacets.width n : ℤ) - x : ℤ) : ℝ) := by push_cast; constructor <;> intro hh <;> linarith
  rw [hr, hf]
  omega

/-- The diagonal support drops directly into the integer sector API. -/
theorem diagonal_support {n : ℕ} (hn : 1 ≤ n) {x y : ℤ}
    (hp : embed (x,y) ∈ hull n) : MehrdadFacets.diagonalLevel n ≤ x + y := by
  have h := support_le hn hp
  rw [supportLevel_eq hn] at h
  change (MehrdadFacets.diagonalLevel n : ℝ) ≤ (x : ℝ) + y at h
  exact_mod_cast h

/-- Every center row of the lower-left sector admits the full geometric Slice API. -/
theorem sector_slice {n : ℕ} (hn : 7 ≤ n) {y : ℤ}
    (hy : MehrdadFacets.sectorStart n ≤ y)
    (hmid : 2 * y ≤ MehrdadFacets.width n) :
    Slice (hull n) n (MehrdadFacets.width n) y
      (MehrdadFacets.row n (MehrdadFacets.diagonalLevel n)) := by
  let L := MehrdadFacets.row n (MehrdadFacets.diagonalLevel n)
  have hvalid := MehrdadFacets.erosion_midpoint_bound hn hy hmid
    (j := y - n) (by omega) (by omega)
  have hvalid' := MehrdadFacets.erosion_midpoint_bound hn hy hmid
    (j := y + n) (by omega) (by omega)
  have hC {v : ℤ} (hv : v ∈ Finset.Icc (y - n) (y + n)) :
      MehrdadFacets.erosionLeft n (MehrdadFacets.fold n v) = innerLeft n L v := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hv
    have he := MehrdadFacets.erosion_candidate_eq_corner_max (n := n) (j := v)
      (by omega) (by omega)
    simpa only [innerLeft, L, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, add_assoc] using he
  have hyv : y ∈ Finset.Icc (y - n) (y + n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfoldy : MehrdadFacets.fold n y = y := min_eq_left (by omega)
  have hCy : MehrdadFacets.erosionLeft n y = innerLeft n L y := by
    simpa only [hfoldy] using hC hyv
  refine ⟨convex_hull_rows n, ?_, ?_, ?_, ?_, ?_⟩
  · intro x v hv hv'
    exact mem_hull_lattice_row (by omega) (by omega) (by omega)
  · intro v hv
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hv
    simpa only [hC hv] using (MehrdadFacets.erosion_midpoint_bound hn hy hmid hl hr).2.2
  · intro v hv
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hv
    obtain ⟨hfl, hfu, hfm⟩ := MehrdadFacets.folded_row_bounds hmid hl hr
    have hL : L (MehrdadFacets.fold n v) = L v := by
      unfold MehrdadFacets.fold
      by_cases h : v ≤ (MehrdadFacets.width n : ℤ) - v
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega)]
        exact MehrdadFacets.row_reflect _ v (by omega) (by omega)
    change L v ≤ L y + n + 1
    rw [← hL]
    exact (MehrdadFacets.neighboring_row_bounds hn hy hmid hfl hfu hfm).1
  · intro v hv
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hv
    obtain ⟨hfl, hfu, hfm⟩ := MehrdadFacets.folded_row_bounds hmid hl hr
    simpa only [hC hv, hCy] using
      (MehrdadFacets.neighboring_row_bounds hn hy hmid hfl hfu hfm).2.1
  · intro v hv
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hv
    simpa only [hC hv, hCy] using MehrdadFacets.full_separation hn hy hmid hl hr

/-- The geometric hypotheses of the sector lower bound follow from membership in
the hull and the sector. The remaining input is the left endpoint hull count. -/
theorem sector_core_of_left_count {n : ℕ} (hn : 7 ≤ n) {x y : ℤ}
    (hxy : x ≤ y) (hmid : 2 * y ≤ MehrdadFacets.width n)
    (hp : (x,y) ∈ ring (hull n) n)
    (hcount : 2*n*n + 2*n + 1 ≤
      (hullNeighbors (hull n) n (MehrdadFacets.row n (MehrdadFacets.diagonalLevel n) y, y)).card) :
    2*n*n + 2*n + 1 ≤ (neighbors (hull n) n (x,y)).card := by
  have hs := diagonal_support (by omega : 1 ≤ n) hp.1
  have hy : MehrdadFacets.sectorStart n ≤ y := by
    unfold MehrdadFacets.diagonalLevel at hs
    unfold MehrdadFacets.sectorStart
    omega
  have s := sector_slice hn hy hmid
  exact MehrdadThinRing.sector_core s.hullRow s.innerNonempty s.leftDrift s.innerDrift
    s.separation hcount (fun _ _ => diagonal_support (by omega : 1 ≤ n)) hmid hxy hp
end MehrdadZonotopeRows
