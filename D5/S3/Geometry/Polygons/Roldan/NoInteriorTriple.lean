/- GID: D5/S3/Geometry/Polygons/Roldan/NoInteriorTriple
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Partitions without an interior triple point have two chord cuts. -/

import D5.S3.Geometry.Polygons.Roldan.Interfaces
import Mathlib.Analysis.Normed.Module.Connected

/-! Partitions without an interior triple point have two chord cuts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.Classification

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open Set

private theorem coord_cont (a : Axis) : Continuous a.coord := by
  cases a
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.add continuous_snd

private theorem coord_combo (a : Axis) (u v : ℝ) (p q : Plane) :
    a.coord (u • p + v • q) = u * a.coord p + v * a.coord q := by
  cases a <;> simp [Axis.coord, smul_eq_mul]
  ring

private theorem hex_mem {n : ℤ} {z : Plane} :
    z ∈ (hex n).region ↔ ∀ a : Axis, -(n : ℝ) ≤ a.coord z ∧ a.coord z ≤ n := by
  constructor
  · intro h a
    cases a
    · simpa [hex, Axis.coord, between] using h.1
    · simpa [hex, Axis.coord, between] using h.2.1
    · simpa [hex, Axis.coord, between] using h.2.2
  · intro h
    simpa only [hex, Bounds.region, mem_ofPred_eq, between, Int.cast_neg, Axis.coord]
      using And.intro (h .x) (And.intro (h .y) (h .sum))

private theorem hex_strict {n : ℤ} {z : Plane} :
    z ∈ (hex n).strict ↔ ∀ a : Axis, -(n : ℝ) < a.coord z ∧ a.coord z < n := by
  constructor
  · intro h a
    cases a
    · exact ⟨by simpa [hex, Axis.coord, between] using h.1, h.2.1⟩
    · exact ⟨by simpa [hex, Axis.coord, between] using h.2.2.1, h.2.2.2.1⟩
    · exact ⟨by simpa [hex, Axis.coord, between] using h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro h
    simpa only [hex, Bounds.strict, mem_ofPred_eq, Int.cast_neg, Axis.coord]
      using And.intro (h .x).1 (And.intro (h .x).2
        (And.intro (h .y).1 (And.intro (h .y).2 (h .sum))))

private theorem strict_hex_convex (n : ℤ) : Convex ℝ (hex n).strict := by
  intro p hp q hq u v hu hv huv
  apply hex_strict.mpr
  intro a
  have hp := hex_strict.mp hp a
  have hq := hex_strict.mp hq a
  rw [coord_combo]
  rcases hu.eq_or_lt with he | hlt
  · have hv' : v = 1 := by linarith
    simpa [← he, hv'] using hq
  · constructor <;>
      nlinarith [mul_nonneg hv (sub_nonneg.mpr hq.1.le),
        mul_nonneg hv (sub_nonneg.mpr hq.2.le),
        mul_pos hlt (sub_pos.mpr hp.1), mul_pos hlt (sub_pos.mpr hp.2),
        congrArg (fun t : ℝ => t * (n : ℝ)) huv]

private theorem strict_subset_hex {n : ℤ} : (hex n).strict ⊆ (hex n).region :=
  fun _ h => hex_mem.mpr (fun a => ⟨(hex_strict.mp h a).1.le, (hex_strict.mp h a).2.le⟩)

theorem mem_real {s : Finset Cell} {z : Plane} :
    z ∈ realization s ↔ ∃ c ∈ s, z ∈ c.region := by
  simp only [realization, mem_iUnion, exists_prop]

theorem closed_real (s : Finset Cell) : IsClosed (realization s) := by
  exact s.finite_toSet.isClosed_biUnion (fun c _ => c.bounds.closed)

theorem center_interior {s : Finset Cell} {c : Cell} (hc : c ∈ s) :
    c.center ∈ interior (realization s) :=
  mem_interior.mpr ⟨c.bounds.strict, fun _ h => mem_real.mpr ⟨c, hc,
    ⟨⟨h.1.le, h.2.1.le⟩, ⟨h.2.2.1.le, h.2.2.2.1.le⟩,
      h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩⟩, c.bounds.strict_open, c.center_strict⟩

private theorem center_strict_hex {n : ℤ} {s : Finset Cell} {c : Cell} (hc : c ∈ s)
    (h : realization s ⊆ (hex n).region) : c.center ∈ (hex n).strict :=
  ((hex n).whole_iff_center c).mp (((hex n).whole_iff_subset c).mpr
    (fun _ hz => h (mem_real.mpr ⟨c, hc, hz⟩)))

private theorem center_exclusive {s t : Finset Cell} {c : Cell} (hc : c ∈ s)
    (h : Disjoint s t) : c.center ∉ realization t := by
  intro hz
  obtain ⟨d, hd, hd'⟩ := mem_real.mp hz
  have hw := d.bounds.whole_of_cell_interior c hd' c.center_strict
  have he : c = d := by
    rcases c with ⟨x,y,_|_⟩ <;> rcases d with ⟨u,v,_|_⟩ <;>
      simp [Bounds.whole, Cell.bounds, Cell.bit] at hw ⊢ <;> omega
  exact Finset.disjoint_left.mp h hc (he ▸ hd)

private theorem strict_side_of_interior {S : Set Plane} {a : Axis} {k : ℤ} {p : Plane}
    (hp : p ∈ interior S) :
    (S ⊆ a.lower k → a.coord p < k) ∧ (S ⊆ a.upper k → (k : ℝ) < a.coord p) := by
  let q : Plane := if a = .y then (0,1) else (1,0)
  have hq : a.coord q = 1 := by cases a <;> simp [q, Axis.coord]
  let V := (fun t : ℝ => (1 : ℝ) • p + t • q) ⁻¹' interior S
  have hV : IsOpen V := isOpen_interior.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ V := by simpa [V] using hp
  obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds h0)
  have step (t : ℝ) (ht : t ∈ Ioo l r) :
      ∃ z ∈ S, a.coord z = a.coord p + t :=
    ⟨_, interior_subset (hsub ht), by rw [coord_combo, one_mul, hq, mul_one]⟩
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := step (r/2) ⟨by linarith, by linarith⟩
    have : a.coord z ≤ k := h hz
    linarith
  · intro h
    obtain ⟨z,hz,he⟩ := step (l/2) ⟨by linarith, by linarith⟩
    have : (k : ℝ) ≤ a.coord z := h hz
    linarith

private theorem rank_plane : 1 < Module.rank ℝ Plane := by
  rw [← Module.finrank_eq_rank]
  norm_num [Plane, Module.finrank_prod]

/-- A polygonal path in an open convex region can avoid a countable set of points. -/
private theorem preconnected_sdiff_countable {U F : Set Plane}
    (hc : Convex ℝ U) (ho : IsOpen U) (hF : F.Countable) : IsPreconnected (U \ F) := by
  by_cases h : (U \ F).Nonempty
  · obtain ⟨a, ha⟩ := h
    apply IsConnected.isPreconnected
    apply IsPathConnected.isConnected
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases eq_or_ne a b with rfl | hab
    · exact JoinedIn.refl ha
    let c := (2 : ℝ)⁻¹ • (a + b)
    let x := (2 : ℝ)⁻¹ • (b - a)
    have Ia : c - x = a := by dsimp [c,x]; module
    have Ib : c + x = b := by dsimp [c,x]; module
    have xc : x ≠ 0 := by simpa [x] using sub_ne_zero.mpr hab.symm
    obtain ⟨y, hy⟩ : ∃ y : Plane, LinearIndependent ℝ ![x, y] :=
      exists_linearIndependent_pair_of_one_lt_rank rank_plane xc
    have hmid : c ∈ U := by
      have h := hc ha.1 hb.1 (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
        (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num)
      simpa only [c, smul_add] using h
    have bad {v : Plane} (hv : c + v ∉ F) (hi : LinearIndependent ℝ ![v,y]) :
        {t : ℝ | (segment ℝ (c + v) (c + t • y) ∩ F).Nonempty}.Countable := by
      apply countable_ofPred_nonempty_of_disjoint _ (fun _ => inter_subset_right) hF
      intro t t' htt'
      change Disjoint (segment ℝ (c + v) (c + t • y) ∩ F) _
      rw [disjoint_left]
      rintro z ⟨hz,hzf⟩ ⟨hz',_⟩
      have he : z ∈ ({c + v} : Set Plane) :=
        (segment_inter_eq_endpoint_of_linearIndependent_of_ne hi htt'.symm c) ▸
          (show z ∈ segment ℝ (c + v) (c + t • y) ∩ segment ℝ (c + v) (c + t' • y)
            from ⟨hz,hz'⟩)
      exact hv ((mem_singleton_iff.mp he) ▸ hzf)
    have hm : c + (-x) = a := by simpa [sub_eq_add_neg] using Ia
    have hneg : LinearIndependent ℝ ![-x,y] := by
      convert hy.units_smul ![-1, 1]
      simp [← List.ofFn_inj]
    have hA := bad (hm.symm ▸ ha.2) hneg
    have hB := bad (Ib.symm ▸ hb.2) hy
    let V := (fun t : ℝ => c + t • y) ⁻¹' U
    have hV : IsOpen V := ho.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : (0 : ℝ) ∈ V := by simpa [V] using hmid
    obtain ⟨t, htV, ht⟩ := ((hA.union hB).dense_compl ℝ).inter_open_nonempty V hV ⟨0, h0⟩
    let z := c + t • y
    have sub (w : Plane) (hw : w ∈ U) (hF' : ¬ (segment ℝ w z ∩ F).Nonempty) :
        segment ℝ w z ⊆ U \ F := fun q hq =>
      ⟨hc.segment_subset hw htV hq, fun hf => hF' ⟨q,hq,hf⟩⟩
    exact (JoinedIn.of_segment_subset (sub a ha.1 (fun h => ht (Or.inl (hm.symm ▸ h))))).trans
      (JoinedIn.of_segment_subset (sub b hb.1 (fun h => ht (Or.inr (Ib.symm ▸ h))))).symm
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

private theorem lattice_countable : {p : Plane | IsLatticePoint p}.Countable := by
  have he : {p : Plane | IsLatticePoint p} =
      Set.range (fun q : ℤ × ℤ => latticePoint q.1 q.2) := by
    ext p
    exact ⟨fun ⟨x,y,h⟩ => ⟨(x,y),h.symm⟩, fun ⟨⟨x,y⟩,h⟩ => ⟨x,y,h.symm⟩⟩
  rw [he]
  exact countable_range _

private theorem contact_in_open {U S T : Set Plane}
    (hc : Convex ℝ U) (ho : IsOpen U) (hS : IsClosed S) (hT : IsClosed T)
    (hcover : U ⊆ S ∪ T) (hs : (U ∩ Tᶜ).Nonempty) (ht : (U ∩ Sᶜ).Nonempty) :
    ∃ z ∈ U, z ∈ S ∩ T ∧ ¬ IsLatticePoint z := by
  by_contra hn
  let F := {p : Plane | IsLatticePoint p}
  have hpre := preconnected_sdiff_countable hc ho lattice_countable
  have witness {Q : Set Plane} (hq : IsOpen Q) (h : (U ∩ Q).Nonempty) :
      ((U \ F) ∩ Q).Nonempty := by
    obtain ⟨z,hz,hnot⟩ := (lattice_countable.dense_compl ℝ).inter_open_nonempty
      _ (ho.inter hq) h
    exact ⟨z, ⟨hz.1,hnot⟩, hz.2⟩
  obtain ⟨z, hz, hzt, hzs⟩ := hpre Tᶜ Sᶜ hT.isOpen_compl hS.isOpen_compl
    (by
      intro z hz
      by_contra h
      exact hn ⟨z,hz.1,⟨by simpa using fun hs => h (Or.inr hs),
        by simpa using fun ht => h (Or.inl ht)⟩,hz.2⟩)
    (witness hT.isOpen_compl hs) (witness hS.isOpen_compl ht)
  exact (hcover hz.1).elim hzs hzt

def side (a : Axis) (k : ℤ) (upper : Bool) : Set Plane :=
  if upper then a.upper k else a.lower k

def strictSide (a : Axis) (k : ℤ) (upper : Bool) : Set Plane :=
  if upper then {p | (k : ℝ) < a.coord p} else {p | a.coord p < k}

private theorem side_open (a : Axis) (k : ℤ) (b : Bool) : IsOpen (strictSide a k b) := by
  cases b
  · exact isOpen_lt (coord_cont a) continuous_const
  · exact isOpen_lt continuous_const (coord_cont a)

private theorem convex_strictSide (a : Axis) (k : ℤ) (b : Bool) :
    Convex ℝ (strictSide a k b) := by
  intro p hp q hq u v hu hv huv
  have lt_combo (c d e : ℝ) (hc : c < e) (hd : d < e) : u*c + v*d < e := by
    rcases hu.eq_or_lt with he | hlt
    · have hv' : v = 1 := by linarith
      simpa [← he, hv'] using hd
    · nlinarith [mul_pos hlt (sub_pos.mpr hc), mul_nonneg hv (sub_nonneg.mpr hd.le),
        congrArg (fun t : ℝ => t * e) huv]
  cases b
  · change a.coord (u • p + v • q) < ↑k
    rw [coord_combo]
    exact lt_combo _ _ _ hp hq
  · change ↑k < a.coord (u • p + v • q)
    rw [coord_combo]
    have h := lt_combo (-(a.coord p)) (-(a.coord q)) (-(k : ℝ))
      (neg_lt_neg hp) (neg_lt_neg hq)
    linarith

theorem strictSide_excludes (a : Axis) (k : ℤ) (b : Bool) :
    Disjoint (strictSide a k b) (side a k (!b)) := by
  rw [Set.disjoint_left]
  cases b
  · exact fun p h h' => (not_lt_of_ge (show (k : ℝ) ≤ a.coord p from h'))
      (show a.coord p < (k : ℝ) from h)
  · exact fun p h h' => (not_lt_of_ge (show a.coord p ≤ (k : ℝ) from h'))
      (show (k : ℝ) < a.coord p from h)

theorem interior_of_side {S : Set Plane} {a : Axis} {k : ℤ} {b : Bool}
    (h : S ⊆ side a k b) : interior S ⊆ strictSide a k b := by
  intro p hp
  cases b
  · exact (strict_side_of_interior hp).1 h
  · exact (strict_side_of_interior hp).2 h

theorem openSegment_side {a : Axis} {k : ℤ} {b : Bool} {z w : Plane}
    (hz : z ∈ strictSide a k b) (hw : w ∈ side a k b) :
    openSegment ℝ z w ⊆ strictSide a k b := by
  rintro _ ⟨u,v,hu,hv,huv,rfl⟩
  have lt_combo (c d e : ℝ) (hc : c < e) (hd : d ≤ e) : u*c + v*d < e := by
    nlinarith [mul_pos hu (sub_pos.mpr hc), mul_nonneg hv.le (sub_nonneg.mpr hd),
      congrArg (fun t : ℝ => t * e) huv]
  cases b
  · change a.coord (u • z + v • w) < ↑k
    rw [coord_combo]
    exact lt_combo _ _ _ hz hw
  · change ↑k < a.coord (u • z + v • w)
    rw [coord_combo]
    have h := lt_combo (-(a.coord z)) (-(a.coord w)) (-(k : ℝ))
      (neg_lt_neg hz) (neg_le_neg hw)
    linarith

private theorem interior_below_hex {n : ℤ} :
    (hex n).strict ⊆ interior (hex n).region :=
  interior_maximal strict_subset_hex (hex n).strict_open

private theorem boundary_contact_eq_chord {n : ℤ} {a : Axis} {k : ℤ} {p q z : Plane}
    (hp : p ∈ a.line k) (hq : q ∈ a.line k)
    (hz : z ∈ segment ℝ p q)
    (hzi : z ∈ (hex n).strict) (hpb : p ∉ (hex n).strict) (hqb : q ∉ (hex n).strict) :
    (hex n).region ∩ a.line k ⊆ segment ℝ p q := by
  let f := fun r : Plane => (if a = .x then Axis.y else Axis.x).coord r
  have inj {u v : Plane} (hu : u ∈ a.line k) (hv : v ∈ a.line k) (he : f u = f v) : u = v := by
    apply Prod.ext
    all_goals cases a <;> simp [f, Axis.coord, Axis.line] at hu hv he ⊢ <;> linarith
  have hline {u v : Plane} (hu : u ∈ a.line k) (hv : v ∈ a.line k) {s t : ℝ}
      (hst : s + t = 1) : s • u + t • v ∈ a.line k := by
    change a.coord u = (k : ℝ) at hu
    change a.coord v = (k : ℝ) at hv
    change a.coord (s • u + t • v) = (k : ℝ)
    rw [coord_combo, hu, hv]
    rw [← add_mul, hst, one_mul]
  have hzl : z ∈ a.line k := by
    obtain ⟨s,t,_,_,hst,rfl⟩ := hz
    exact hline hp hq hst
  have hbetween : f z ∈ segment ℝ (f p) (f q) := by
    obtain ⟨s,t,hs',ht',hst,rfl⟩ := hz
    exact ⟨s,t,hs',ht',hst,(coord_combo _ _ _ _ _).symm⟩
  have hstrict_combo {w : Plane} (hw : w ∈ (hex n).region) {s t : ℝ}
      (hs' : 0 < s) (ht' : 0 < t) (hst : s + t = 1) :
      s • z + t • w ∈ (hex n).strict := by
    apply hex_strict.mpr
    intro b
    have hz' := hex_strict.mp hzi b
    have hw' := hex_mem.mp hw b
    rw [coord_combo]
    constructor <;> nlinarith [mul_pos hs' (sub_pos.mpr hz'.1),
      mul_pos hs' (sub_pos.mpr hz'.2), mul_nonneg ht'.le (sub_nonneg.mpr hw'.1),
      mul_nonneg ht'.le (sub_nonneg.mpr hw'.2), congrArg (fun t : ℝ => t * (n : ℝ)) hst]
  intro w ⟨hw,hwline⟩
  have restrict {u : Plane} (hu : u ∈ a.line k) (hub : u ∉ (hex n).strict)
      (huw : f u ∈ openSegment ℝ (f z) (f w)) : False := by
    obtain ⟨s,t,hs',ht',hst,hfw⟩ := huw
    have he : s • z + t • w = u := inj (hline hzl hwline hst) hu
      ((coord_combo _ _ _ _ _).trans hfw)
    exact hub (he ▸ hstrict_combo hw hs' ht' hst)
  have hproj : f w ∈ segment ℝ (f p) (f q) := by
    rcases le_total (f p) (f q) with h | h
    · rw [segment_eq_Icc h] at hbetween ⊢
      constructor
      · by_contra! hlt
        have hpz : f p < f z := lt_of_le_of_ne hbetween.1 (fun e => hpb (inj hp hzl e ▸ hzi))
        apply restrict hp hpb
        rw [openSegment_symm, openSegment_eq_Ioo (hlt.trans hpz)]
        exact ⟨hlt,hpz⟩
      · by_contra! hlt
        have hqz : f z < f q := lt_of_le_of_ne hbetween.2 (fun e => hqb (inj hzl hq e ▸ hzi))
        apply restrict hq hqb
        rw [openSegment_eq_Ioo (hqz.trans hlt)]
        exact ⟨hqz,hlt⟩
    · rw [segment_symm, segment_eq_Icc h] at hbetween ⊢
      constructor
      · by_contra! hlt
        have hqz : f q < f z := lt_of_le_of_ne hbetween.1 (fun e => hqb (inj hq hzl e ▸ hzi))
        apply restrict hq hqb
        rw [openSegment_symm, openSegment_eq_Ioo (hlt.trans hqz)]
        exact ⟨hlt,hqz⟩
      · by_contra! hlt
        have hpz : f z < f p := lt_of_le_of_ne hbetween.2 (fun e => hpb (inj hzl hp e ▸ hzi))
        apply restrict hp hpb
        rw [openSegment_eq_Ioo (hpz.trans hlt)]
        exact ⟨hpz,hlt⟩
  obtain ⟨s,t,hs',ht',hst,he⟩ := hproj
  exact ⟨s,t,hs',ht',hst,inj (hline hp hq hst) hwline ((coord_combo _ _ _ _ _).trans he)⟩

def cells (p : Pieces) (i : Fin 3) : Finset Cell := ![p.first,p.second,p.third] i

theorem perm_cover {n : ℤ} {p : Pieces} (hn : 0 < n) (hp : p.Partitions n)
    (σ : Equiv.Perm (Fin 3)) :
    piece p (σ 0) ∪ piece p (σ 1) ∪ piece p (σ 2) = (hex n).region := by
  rw [← p.realization_cover hn hp]
  have cover_iff (z : Plane) (τ : Equiv.Perm (Fin 3)) :
      z ∈ piece p (τ 0) ∪ piece p (τ 1) ∪ piece p (τ 2) ↔
        ∃ i : Fin 3, z ∈ piece p i := by
    constructor
    · rintro ((h | h) | h)
      · exact ⟨τ 0,h⟩
      · exact ⟨τ 1,h⟩
      · exact ⟨τ 2,h⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := τ.surjective i
      fin_cases j
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  ext z
  exact (cover_iff z σ).trans (cover_iff z (Equiv.refl _)).symm

theorem cells_disjoint {n : ℤ} {p : Pieces} (hp : p.Partitions n)
    {i j : Fin 3} (h : i ≠ j) : Disjoint (cells p i) (cells p j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact (h rfl).elim
    | exact hp.2.1
    | exact hp.2.2.1
    | exact hp.2.2.2.1
    | exact hp.2.1.symm
    | exact hp.2.2.1.symm
    | exact hp.2.2.2.1.symm

theorem cells_nonempty {n : ℤ} {p : Pieces} (hp : p.Partitions n)
    (i : Fin 3) : (cells p i).Nonempty := by
  fin_cases i
  · exact hp.2.2.2.2.1
  · exact hp.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.1

theorem piece_convex {n : ℤ} {p : Pieces} (hp : p.Partitions n)
    (i : Fin 3) : Convex ℝ (piece p i) := by
  fin_cases i
  · exact hp.2.2.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.2.2.2

theorem piece_subset_hex {n : ℤ} {p : Pieces} (hn : 0 < n) (hp : p.Partitions n)
    (i : Fin 3) : piece p i ⊆ (hex n).region := by
  rw [← p.realization_cover hn hp]
  intro z hz
  fin_cases i
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hz)
  · exact Or.inr hz

theorem perm_of_pair {i j : Fin 3} (h : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩

theorem center_in_piece {p : Pieces} {i : Fin 3} {c : Cell} (hc : c ∈ cells p i) :
    c.center ∈ piece p i := interior_subset (center_interior hc)

private theorem strict_hex_interior {n : ℤ} : interior (hex n).region ⊆ (hex n).strict := by
  intro z hz
  apply hex_strict.mpr
  intro a
  have h₁ := (strict_side_of_interior (a := a) (k := -n) hz).2
    (fun _ hw => by simpa only [Axis.upper, mem_ofPred_eq, Int.cast_neg] using (hex_mem.mp hw a).1)
  exact ⟨by simpa only [Int.cast_neg] using h₁,
    (strict_side_of_interior (a := a) (k := n) hz).1 (fun _ hw => (hex_mem.mp hw a).2)⟩

private theorem interior_disjoint_real {s t : Finset Cell} (h : Disjoint s t) :
    Disjoint (interior (realization s)) (realization t) := by
  rw [disjoint_left]
  intro z hz hzt
  obtain ⟨d,hd,hzd⟩ := mem_real.mp hzt
  have hdc : d.center ∈ interior d.region := by
    simpa [realization] using (center_interior (Finset.mem_singleton_self d))
  have hop := d.bounds.convex.openSegment_self_interior_subset_interior hzd hdc
  have hzcl := segment_subset_closure_openSegment (left_mem_segment ℝ z d.center)
  obtain ⟨w, hws, hw⟩ := mem_closure_iff.mp hzcl _ isOpen_interior hz
  have hstrict : w ∈ d.bounds.strict := by
    have hi := hop hw
    have coord (a : Axis) (k l : ℤ) (hl : d.region ⊆ a.upper k)
        (hu : d.region ⊆ a.lower l) : (k : ℝ) < a.coord w ∧ a.coord w < l :=
      ⟨(strict_side_of_interior hi).2 hl, (strict_side_of_interior hi).1 hu⟩
    have hx := coord .x d.x (d.x+1) (fun _ h => h.1.1) (fun _ h => h.1.2)
    have hy := coord .y d.y (d.y+1) (fun _ h => h.2.1.1) (fun _ h => h.2.1.2)
    have hs := coord .sum (d.x+d.y+d.bit) (d.x+d.y+d.bit+1)
      (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
    exact ⟨hx.1,hx.2,hy.1,hy.2,hs.1,hs.2⟩
  obtain ⟨c,hc,hwc⟩ := mem_real.mp (interior_subset hws)
  have hw := c.bounds.whole_of_cell_interior d hwc hstrict
  have he : c = d := by
    rcases c with ⟨x,y,_|_⟩ <;> rcases d with ⟨u,v,_|_⟩ <;>
      simp [Bounds.whole, Cell.bounds, Cell.bit] at hw ⊢ <;> omega
  exact Finset.disjoint_left.mp h hc (he ▸ hd)

private theorem same_side_of_chord {n : ℤ} {s t : Finset Cell} {a : Axis} {k : ℤ}
    (hst : Disjoint s t) (ht : Convex ℝ (realization t)) (htne : t.Nonempty)
    (hth : realization t ⊆ (hex n).region)
    (hchord : (hex n).region ∩ a.line k ⊆ realization s) :
    ∃ b : Bool, realization t ⊆ side a k b := by
  obtain ⟨c,hc⟩ := htne
  have hi := center_interior hc
  have no_cross {q : Plane} (hq : q ∈ realization t)
      (hcross : ((a.coord c.center < k ∧ (k : ℝ) < a.coord q) ∨
        (a.coord q < k ∧ (k : ℝ) < a.coord c.center))) : False := by
    have hproj : (k : ℝ) ∈ openSegment ℝ (a.coord c.center) (a.coord q) := by
      rcases hcross with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [openSegment_eq_Ioo (h₁.trans h₂)]
        exact ⟨h₁,h₂⟩
      · rw [openSegment_symm, openSegment_eq_Ioo (h₁.trans h₂)]
        exact ⟨h₁,h₂⟩
    obtain ⟨u,v,hu,hv,huv,he⟩ := hproj
    let z := u • c.center + v • q
    have hzi : z ∈ interior (realization t) :=
      ht.combo_interior_self_mem_interior hi hq hu hv.le huv
    have hzs : z ∈ realization s := hchord
      ⟨hth (interior_subset hzi), (coord_combo a u v _ _).trans he⟩
    exact disjoint_left.mp (interior_disjoint_real hst.symm) hzi hzs
  rcases lt_trichotomy (a.coord c.center) (k : ℝ) with h | h | h
  · refine ⟨false, fun q hq => ?_⟩
    exact le_of_not_gt (fun hq' => no_cross hq (Or.inl ⟨h,hq'⟩))
  · exact False.elim (disjoint_left.mp (interior_disjoint_real hst.symm) hi
      (hchord ⟨hth (interior_subset hi),h⟩))
  · refine ⟨true, fun q hq => ?_⟩
    exact le_of_not_gt (fun hq' => no_cross hq (Or.inr ⟨hq',h⟩))

theorem close_openSegment {P : Set Plane} (hP : IsClosed P) {z w : Plane}
    (h : openSegment ℝ z w ⊆ P) : w ∈ P := by
  rw [← hP.closure_eq]
  exact closure_mono h (segment_subset_closure_openSegment (right_mem_segment ℝ z w))

private theorem fill_cap {n : ℤ} {s t u : Finset Cell} {a : Axis} {k : ℤ} {b : Bool}
    (hcover : realization s ∪ realization t ∪ realization u = (hex n).region)
    (hs : realization s ⊆ side a k b) (ht : realization t ⊆ side a k (!b))
    (hu : realization u ⊆ side a k (!b)) (hne : s.Nonempty) :
    realization s = (hex n).region ∩ side a k b := by
  have hsh : realization s ⊆ (hex n).region := by
    rw [← hcover]
    exact fun _ h => Or.inl (Or.inl h)
  refine Subset.antisymm (fun z hz => ⟨hsh hz,hs hz⟩) ?_
  obtain ⟨c,hc⟩ := hne
  have hci := center_interior hc
  intro w hw
  apply close_openSegment (closed_real s) (z := c.center)
  intro z hz
  have hzh := (hex n).convex.openSegment_subset (hsh (interior_subset hci)) hw.1 hz
  have hzb := openSegment_side (interior_of_side hs hci) hw.2 hz
  rw [← hcover] at hzh
  rcases hzh with (hz' | hz') | hz'
  · exact hz'
  · exact (disjoint_left.mp (strictSide_excludes a k b) hzb (ht hz')).elim
  · exact (disjoint_left.mp (strictSide_excludes a k b) hzb (hu hz')).elim

private theorem split_remainder {n : ℤ} {s t u : Finset Cell} {a : Axis} {k : ℤ} {r : Bool}
    (hcover : realization s ∪ realization t ∪ realization u = (hex n).region)
    (hs : realization s ⊆ side a k (!r)) (ht : realization t ⊆ side a k r)
    (hu : realization u ⊆ side a k r) (htu : Disjoint t u)
    (htc : Convex ℝ (realization t)) (huc : Convex ℝ (realization u))
    (htne : t.Nonempty) (hune : u.Nonempty) :
    ∃ (b : Axis) (l : ℤ) (v : Bool),
      realization t = (hex n).region ∩ side a k r ∩ side b l v ∧
      realization u = (hex n).region ∩ side a k r ∩ side b l (!v) := by
  have hth : realization t ⊆ (hex n).region := by
    rw [← hcover]
    exact fun _ h => Or.inl (Or.inr h)
  have huh : realization u ⊆ (hex n).region := by
    rw [← hcover]
    exact fun _ h => Or.inr h
  obtain ⟨c,hc⟩ := htne
  obtain ⟨d,hd⟩ := hune
  have hci := center_interior hc
  have hdi := center_interior hd
  let U := (hex n).strict ∩ strictSide a k r
  have coverU : U ⊆ realization t ∪ realization u := by
    intro z hz
    have hh := strict_subset_hex hz.1
    rw [← hcover] at hh
    rcases hh with (hs' | ht') | hu'
    · exact (disjoint_left.mp (strictSide_excludes a k r) hz.2 (hs hs')).elim
    · exact Or.inl ht'
    · exact Or.inr hu'
  obtain ⟨z,_,hz,hnz⟩ := contact_in_open
    ((strict_hex_convex n).inter (convex_strictSide a k r))
    ((hex n).strict_open.inter (side_open a k r)) (closed_real t) (closed_real u) coverU
    ⟨c.center, ⟨center_strict_hex hc hth, interior_of_side ht hci⟩, center_exclusive hc htu⟩
    ⟨d.center, ⟨center_strict_hex hd huh, interior_of_side hu hdi⟩, center_exclusive hd htu.symm⟩
  obtain ⟨b,l,_,hsep⟩ := separatingLine_of_nonvertex htu htc huc hz hnz
  have fill {P Q : Set Plane} {v : Bool} {q : Plane} (hP : IsClosed P)
      (hH : P ⊆ (hex n).region) (ha : P ⊆ side a k r)
      (hb : P ⊆ side b l v) (hq : q ∈ interior P)
      (hc : q ∈ (hex n).strict) (hQ : Q ⊆ side b l (!v))
      (hU : U ⊆ P ∪ Q) : P = (hex n).region ∩ side a k r ∩ side b l v := by
    refine Subset.antisymm (fun _ hw => ⟨⟨hH hw,ha hw⟩,hb hw⟩) ?_
    intro w hw
    apply close_openSegment hP (z := q)
    intro z hz
    have hzu : z ∈ U :=
      ⟨strict_hex_interior ((hex n).convex.openSegment_interior_self_subset_interior
        (interior_below_hex hc) hw.1.1 hz), openSegment_side (interior_of_side ha hq) hw.1.2 hz⟩
    rcases hU hzu with h | h
    · exact h
    · exact (disjoint_left.mp (strictSide_excludes b l v)
        (openSegment_side (interior_of_side hb hq) hw.2 hz) (hQ h)).elim
  rcases hsep with ⟨ht',hu'⟩ | ⟨ht',hu'⟩
  · exact ⟨b,l,false, fill (closed_real t) hth ht ht' hci (center_strict_hex hc hth) hu' coverU,
      fill (closed_real u) huh hu hu' hdi (center_strict_hex hd huh) ht'
        (by simpa only [union_comm] using coverU)⟩
  · exact ⟨b,l,true, fill (closed_real t) hth ht ht' hci (center_strict_hex hc hth) hu' coverU,
      fill (closed_real u) huh hu hu' hdi (center_strict_hex hd huh) ht'
        (by simpa only [union_comm] using coverU)⟩

theorem ne_perm {σ : Equiv.Perm (Fin 3)} {i j : Fin 3} (h : i ≠ j) :
    σ i ≠ σ j := fun he => h (σ.injective he)

theorem twoChord_of_sides {n : ℤ} {p : Pieces} (hn : 0 < n) (hp : p.Partitions n)
    (σ : Equiv.Perm (Fin 3)) {a : Axis} {k : ℤ} {b : Bool}
    (h₀ : piece p (σ 0) ⊆ side a k b) (h₁ : piece p (σ 1) ⊆ side a k (!b))
    (h₂ : piece p (σ 2) ⊆ side a k (!b)) : TwoChordForm n p := by
  have hcap := fill_cap (perm_cover hn hp σ) h₀ h₁ h₂ (cells_nonempty hp (σ 0))
  obtain ⟨c,l,v,ht,hu⟩ := split_remainder (r := !b) (perm_cover hn hp σ)
    (show realization (cells p (σ 0)) ⊆ side a k (!(!b)) from by
      rw [Bool.not_not]
      exact h₀) h₁ h₂ (cells_disjoint hp (ne_perm (by decide)))
    (piece_convex hp (σ 1)) (piece_convex hp (σ 2)) (cells_nonempty hp (σ 1))
    (cells_nonempty hp (σ 2))
  cases v
  · refine ⟨σ,a,c,k,l,b, hcap, ?_, ?_⟩
    all_goals cases b <;> first | exact ht | exact hu
  · let τ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans σ
    have e₀ : τ 0 = σ 0 := congrArg σ (by decide : Equiv.swap (1 : Fin 3) 2 0 = 0)
    have e₁ : τ 1 = σ 2 := congrArg σ (by decide : Equiv.swap (1 : Fin 3) 2 1 = 2)
    have e₂ : τ 2 = σ 1 := congrArg σ (by decide : Equiv.swap (1 : Fin 3) 2 2 = 1)
    refine ⟨τ,a,c,k,l,b, ?_⟩
    dsimp only
    rw [e₀,e₁,e₂]
    cases b <;> exact ⟨hcap, hu, ht⟩

private theorem twoChord_of_full_interface {n : ℤ} {p : Pieces}
    (hn : 0 < n) (hp : p.Partitions n) (σ : Equiv.Perm (Fin 3))
    {a : Axis} {k : ℤ} {b : Bool}
    (h₀ : piece p (σ 0) ⊆ side a k b) (h₁ : piece p (σ 1) ⊆ side a k (!b))
    (hchord : (hex n).region ∩ a.line k ⊆ piece p (σ 0) ∩ piece p (σ 1)) :
    TwoChordForm n p := by
  obtain ⟨v,hv⟩ := same_side_of_chord (cells_disjoint hp (ne_perm (by decide : (0 : Fin 3) ≠ 2)))
    (piece_convex hp (σ 2)) (cells_nonempty hp (σ 2))
    (piece_subset_hex hn hp (σ 2)) (hchord.trans inter_subset_left)
  by_cases he : v = !b
  · exact twoChord_of_sides hn hp σ h₀ h₁ (he ▸ hv)
  · have he' : v = b := by cases v <;> cases b <;> simp_all
    let τ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans σ
    have e₀ : τ 0 = σ 1 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 1 0 = 1)
    have e₁ : τ 1 = σ 0 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 1 1 = 0)
    have e₂ : τ 2 = σ 2 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 1 2 = 2)
    apply twoChord_of_sides hn hp τ (b := !b) (a := a) (k := k)
    · simpa only [e₀] using h₁
    · simpa only [e₁, Bool.not_not] using h₀
    · rw [e₂, Bool.not_not, ← he']
      exact hv

/-- An interior triple point belongs to all three closed realizations. -/
def HasInteriorTriple (n : ℤ) (p : Pieces) : Prop :=
  ∃ z ∈ (hex n).strict, ∀ i : Fin 3, z ∈ piece p i

private theorem interior_pair_contact {n : ℤ} {p : Pieces} (hn : 0 < n)
    (hp : p.Partitions n) :
    ∃ (σ : Equiv.Perm (Fin 3)) (z : Plane), z ∈ (hex n).strict ∧
      z ∈ piece p (σ 0) ∩ piece p (σ 1) ∧ ¬ IsLatticePoint z := by
  have hcover := perm_cover hn hp (Equiv.refl (Fin 3))
  let S := piece p 0
  let T := piece p 1 ∪ piece p 2
  have hcov : (hex n).strict ⊆ S ∪ T := by
    rw [← union_assoc]
    exact strict_subset_hex.trans hcover.ge
  obtain ⟨c,hc⟩ := cells_nonempty hp 0
  obtain ⟨d,hd⟩ := cells_nonempty hp 1
  have hs : ((hex n).strict ∩ Tᶜ).Nonempty :=
    ⟨c.center,center_strict_hex hc (piece_subset_hex hn hp 0), fun h =>
      h.elim (center_exclusive hc (cells_disjoint hp (by decide : (0 : Fin 3) ≠ 1)))
        (center_exclusive hc (cells_disjoint hp (by decide : (0 : Fin 3) ≠ 2)))⟩
  have ht : ((hex n).strict ∩ Sᶜ).Nonempty :=
    ⟨d.center,center_strict_hex hd (piece_subset_hex hn hp 1),
      center_exclusive hd (cells_disjoint hp (by decide : (1 : Fin 3) ≠ 0))⟩
  obtain ⟨z,hzh,⟨hz₀,hzt⟩,hzl⟩ := contact_in_open (strict_hex_convex n) (hex n).strict_open
    (closed_real (cells p 0)) ((closed_real (cells p 1)).union (closed_real (cells p 2))) hcov hs ht
  rcases hzt with hz₁ | hz₂
  · exact ⟨Equiv.refl _, z, hzh, ⟨hz₀,hz₁⟩, hzl⟩
  · exact ⟨Equiv.swap 1 2, z, hzh, ⟨hz₀,hz₂⟩, hzl⟩

/-- A partition with no interior triple point is cut by two lattice chords. -/
theorem twoChord_of_noInteriorTriple {n : ℤ} {p : Pieces}
    (hn : 0 < n) (hp : p.Partitions n) (htr : ¬ HasInteriorTriple n p) : TwoChordForm n p := by
  obtain ⟨σ,z,hzh,hz,hzl⟩ := interior_pair_contact hn hp
  rcases flat_interface (cells_disjoint hp (ne_perm (by decide : (0 : Fin 3) ≠ 1)))
    (piece_convex hp (σ 0)) (piece_convex hp (σ 1)) with hempty | hpoint | hseg
  · change piece p (σ 0) ∩ piece p (σ 1) = ∅ at hempty
    rw [hempty] at hz
    exact hz.elim
  · obtain ⟨v,hv,he⟩ := hpoint
    change piece p (σ 0) ∩ piece p (σ 1) = {v} at he
    rw [he] at hz
    exact (hzl (mem_singleton_iff.mp hz ▸ hv)).elim
  · obtain ⟨a,k,v,w,_,_,_,hv,hw,hs,hsep⟩ := hseg
    change piece p (σ 0) ∩ piece p (σ 1) = segment ℝ v w at hs
    have hboundary {x y : Plane} (hx : x ∈ a.line k)
        (hs' : piece p (σ 0) ∩ piece p (σ 1) = segment ℝ x y) :
        x ∉ (hex n).strict := by
      intro hxh
      apply htr
      have hx₀₁ : x ∈ piece p (σ 0) ∩ piece p (σ 1) := hs'.symm ▸ left_mem_segment ℝ x y
      have hx₂ : x ∈ piece p (σ 2) :=
        interior_interface_endpoint (perm_cover hn hp σ) hxh hx hs' hsep
      refine ⟨x,hxh,fun i => ?_⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      fin_cases j
      · exact hx₀₁.1
      · exact hx₀₁.2
      · exact hx₂
    have hchord : (hex n).region ∩ a.line k ⊆ piece p (σ 0) ∩ piece p (σ 1) := by
      rw [hs]
      exact boundary_contact_eq_chord hv hw (hs ▸ hz) hzh
        (hboundary hv hs) (hboundary hw (hs.trans (segment_symm ℝ v w)))
    rcases hsep with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact twoChord_of_full_interface hn hp σ (b := false) h₀ h₁ hchord
    · exact twoChord_of_full_interface hn hp σ (b := true) h₀ h₁ hchord

end D5.S3.Geometry.Polygons.Roldan.Classification
