/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/ThreeBounds
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Two-chord partitions of a convex lattice box into three pieces. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.ChordCase
import D5.S3.Geometry.Polygons.Roldan.NoInteriorTriple

/-! Two-chord partitions of a convex lattice box into three pieces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeBounds

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces
open D5.S3.Geometry.Polygons.Roldan.Classification
open Set

open private center_exclusive
  from D5.S3.Geometry.Polygons.Roldan.NoInteriorTriple
open private strict_side_of_interior from D5.S3.Geometry.Polygons.Roldan.NoInteriorTriple
open private exists_along_sides line_in_interface_of_open_cover Axis.onLine Axis.onLine_mem
  Axis.continuous_onLine Axis.along Axis.along_onLine Axis.onLine_along Axis.coord_combo
  from D5.S3.Geometry.Polygons.Roldan.Interfaces

/-- Three nonempty pairwise cell-disjoint convex pieces in a common lattice box. -/
def Partitions (B : Bounds) (p : Pieces) : Prop :=
  p.first ∪ p.second ∪ p.third = B.cells ∧
  Disjoint p.first p.second ∧ Disjoint p.first p.third ∧ Disjoint p.second p.third ∧
  p.first.Nonempty ∧ p.second.Nonempty ∧ p.third.Nonempty ∧
  Convex ℝ (realization p.first) ∧ Convex ℝ (realization p.second) ∧
  Convex ℝ (realization p.third)

/-- The first cut takes one side of a lattice line. The second cut clips
    both sides of another lattice line to the remainder. -/
def TwoChordForm (B : Bounds) (p : Pieces) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (a b : Axis) (k l : ℤ) (upperFirst : Bool),
    let H := B.region
    let near := if upperFirst then a.upper k else a.lower k
    let far := if upperFirst then a.lower k else a.upper k
    Interfaces.piece p (σ 0) = H ∩ near ∧
    Interfaces.piece p (σ 1) = H ∩ far ∩ b.lower l ∧
    Interfaces.piece p (σ 2) = H ∩ far ∩ b.upper l

/-- The class-A cones have boundary rays in the directions 0°, 120°, 240°.
    Reversing all six inequalities gives the opposite class. -/
def YForm (B : Bounds) (p : Pieces) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (x y : ℤ) (opposite : Bool),
    latticePoint x y ∈ B.strict ∧
    let H := B.region
    let lower := if opposite then Axis.upper else Axis.lower
    let upper := if opposite then Axis.lower else Axis.upper
    Interfaces.piece p (σ 0) = H ∩ upper .y y ∩ upper .sum (x + y) ∧
    Interfaces.piece p (σ 1) = H ∩ lower .x x ∩ lower .sum (x + y) ∧
    Interfaces.piece p (σ 2) = H ∩ upper .x x ∩ lower .y y

private theorem center_strict_bounds {B : Bounds} {s : Finset Cell} {c : Cell}
    (hc : c ∈ s) (hB : realization s ⊆ B.region) : c.center ∈ interior B.region :=
  interior_mono hB (center_interior hc)

theorem perm_cover {B : Bounds} {p : Pieces} (hp : Partitions B p)
    (σ : Equiv.Perm (Fin 3)) :
    Interfaces.piece p (σ 0) ∪ Interfaces.piece p (σ 1) ∪ Interfaces.piece p (σ 2) = B.region := by
  have hstrict : B.strict.Nonempty := by
    obtain ⟨c,hc⟩ := hp.2.2.2.2.1
    refine ⟨c.center, ?_⟩
    exact (B.whole_iff_center c).mp (B.mem_cells c |>.mp
        (hp.1 ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hc)))
  have hr : Interfaces.piece p 0 ∪ Interfaces.piece p 1 ∪ Interfaces.piece p 2 = B.region := by
    rw [← B.realization_cells hstrict, ← hp.1]
    change realization p.first ∪ realization p.second ∪ realization p.third = _
    simp only [realization_union]
  rw [← hr]
  have cover_iff (z : Plane) (τ : Equiv.Perm (Fin 3)) :
      z ∈ Interfaces.piece p (τ 0) ∪ Interfaces.piece p (τ 1) ∪ Interfaces.piece p (τ 2) ↔
        ∃ i : Fin 3, z ∈ Interfaces.piece p i := by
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

theorem cells_disjoint {B : Bounds} {p : Pieces} (hp : Partitions B p)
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

theorem cells_nonempty {B : Bounds} {p : Pieces} (hp : Partitions B p)
    (i : Fin 3) : (cells p i).Nonempty := by
  fin_cases i
  · exact hp.2.2.2.2.1
  · exact hp.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.1

theorem piece_convex {B : Bounds} {p : Pieces} (hp : Partitions B p)
    (i : Fin 3) : Convex ℝ (Interfaces.piece p i) := by
  fin_cases i
  · exact hp.2.2.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.2.2.2

theorem piece_subset_bounds {B : Bounds} {p : Pieces} (hp : Partitions B p)
    (i : Fin 3) : Interfaces.piece p i ⊆ B.region := by
  rw [← perm_cover hp (Equiv.refl (Fin 3))]
  fin_cases i
  · exact fun _ h => Or.inl (Or.inl h)
  · exact fun _ h => Or.inl (Or.inr h)
  · exact fun _ h => Or.inr h

private theorem same_side_of_chord {B : Bounds} {s t : Finset Cell} {a : Axis} {k : ℤ}
    (hst : Disjoint s t) (ht : Convex ℝ (realization t)) (htne : t.Nonempty)
    (hth : realization t ⊆ B.region)
    (hchord : B.region ∩ a.line k ⊆ realization s) :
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

private theorem fill_cap {B : Bounds} {s t u : Finset Cell} {a : Axis} {k : ℤ} {b : Bool}
    (hcover : realization s ∪ realization t ∪ realization u = B.region)
    (hs : realization s ⊆ side a k b) (ht : realization t ⊆ side a k (!b))
    (hu : realization u ⊆ side a k (!b)) (hne : s.Nonempty) :
    realization s = B.region ∩ side a k b := by
  have hsh : realization s ⊆ B.region := by
    rw [← hcover]
    exact fun _ h => Or.inl (Or.inl h)
  refine Subset.antisymm (fun z hz => ⟨hsh hz,hs hz⟩) ?_
  obtain ⟨c,hc⟩ := hne
  have hci := center_interior hc
  intro w hw
  apply close_openSegment (closed_real s) (z := c.center)
  intro z hz
  have hzh := B.convex.openSegment_subset (hsh (interior_subset hci)) hw.1 hz
  have hzb := openSegment_side (interior_of_side hs hci) hw.2 hz
  rw [← hcover] at hzh
  rcases hzh with (hz' | hz') | hz'
  · exact hz'
  · exact (disjoint_left.mp (strictSide_excludes a k b) hzb (ht hz')).elim
  · exact (disjoint_left.mp (strictSide_excludes a k b) hzb (hu hz')).elim

theorem twoChord_of_sides {B : Bounds} {p : Pieces} (hp : Partitions B p)
    (σ : Equiv.Perm (Fin 3)) {a : Axis} {k : ℤ} {b : Bool}
    (h₀ : Interfaces.piece p (σ 0) ⊆ side a k b) (h₁ : Interfaces.piece p (σ 1) ⊆ side a k (!b))
    (h₂ : Interfaces.piece p (σ 2) ⊆ side a k (!b)) : TwoChordForm B p := by
  have hcap := fill_cap (perm_cover hp σ) h₀ h₁ h₂ (cells_nonempty hp (σ 0))
  have hcover : Interfaces.piece p (σ 1) ∪ Interfaces.piece p (σ 2) = B.region ∩ side a k (!b) := by
    apply Subset.antisymm
    · rintro z (h | h)
      · exact ⟨piece_subset_bounds hp _ h,h₁ h⟩
      · exact ⟨piece_subset_bounds hp _ h,h₂ h⟩
    · obtain ⟨c,hc⟩ := cells_nonempty hp (σ 1)
      have hci := center_interior hc
      intro w hw
      apply close_openSegment ((closed_real _).union (closed_real _)) (z := c.center)
      intro z hz
      have hzh := B.convex.openSegment_subset
        (piece_subset_bounds hp _ (interior_subset hci)) hw.1 hz
      have hzs := openSegment_side (interior_of_side h₁ hci) hw.2 hz
      rw [← perm_cover hp σ] at hzh
      rcases hzh with (hz' | hz') | hz'
      · exact (disjoint_left.mp (strictSide_excludes a k (!b)) hzs
          (by simpa only [Bool.not_not] using h₀ hz')).elim
      · exact Or.inl hz'
      · exact Or.inr hz'
  have convexSide : Convex ℝ (side a k (!b)) := by
    cases a <;> cases b
    all_goals
      intro z hz w hw u v hu hv huv
      simp only [side, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Axis.upper,
        Axis.lower, Axis.coord, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul] at hz hw ⊢
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hz), mul_nonneg hv (sub_nonneg.mpr hw),
        congrArg (fun g : ℝ => g*(k : ℝ)) huv]
  obtain ⟨c,l,v,ht,hu⟩ := D5.S3.Geometry.Polygons.Roldan.FourPiece.two_cell_pieces_split
    (B.convex.inter convexSide) hcover
    (cells_nonempty hp (σ 1)) (cells_nonempty hp (σ 2))
    (cells_disjoint hp (ne_perm (by decide))) (piece_convex hp (σ 1)) (piece_convex hp (σ 2))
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

private theorem twoChord_of_full_interface {B : Bounds} {p : Pieces}
    (hp : Partitions B p) (σ : Equiv.Perm (Fin 3))
    {a : Axis} {k : ℤ} {b : Bool}
    (h₀ : Interfaces.piece p (σ 0) ⊆ side a k b) (h₁ : Interfaces.piece p (σ 1) ⊆ side a k (!b))
    (hchord : B.region ∩ a.line k ⊆ Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1)) :
    TwoChordForm B p := by
  obtain ⟨v,hv⟩ := same_side_of_chord (cells_disjoint hp (ne_perm (by decide : (0 : Fin 3) ≠ 2)))
    (piece_convex hp (σ 2)) (cells_nonempty hp (σ 2))
    (piece_subset_bounds hp (σ 2)) (hchord.trans inter_subset_left)
  by_cases he : v = !b
  · exact twoChord_of_sides hp σ h₀ h₁ (he ▸ hv)
  · have he' : v = b := by cases v <;> cases b <;> simp_all
    let τ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans σ
    have e₀ : τ 0 = σ 1 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 1 0 = 1)
    have e₁ : τ 1 = σ 0 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 1 1 = 0)
    have e₂ : τ 2 = σ 2 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 1 2 = 2)
    apply twoChord_of_sides hp τ (b := !b) (a := a) (k := k)
    · simpa only [e₀] using h₁
    · simpa only [e₁, Bool.not_not] using h₀
    · rw [e₂, Bool.not_not, ← he']
      exact hv

private theorem bounds_interface_endpoint {B : Bounds} {s t u : Finset Cell}
    (hcover : realization s ∪ realization t ∪ realization u = B.region)
    {a : Axis} {k : ℤ} {p q : Plane} (hp : p ∈ interior B.region)
    (hpLine : p ∈ a.line k)
    (hseg : realization s ∩ realization t = segment ℝ p q)
    (hsep : (realization s ⊆ a.lower k ∧ realization t ⊆ a.upper k) ∨
      (realization s ⊆ a.upper k ∧ realization t ⊆ a.lower k)) :
    p ∈ realization u := by
  by_contra hpu
  let U := interior B.region \ realization u
  have hU : IsOpen U := isOpen_interior.sdiff (closed_real u)
  have hsub : U ⊆ realization s ∪ realization t := by
    rintro z ⟨hz, hzu⟩
    have hz' : z ∈ B.region := interior_subset hz
    rw [← hcover] at hz'
    exact hz'.resolve_right hzu
  have hline : U ∩ a.line k ⊆ realization s ∩ realization t := by
    have hs := closed_real s
    have ht := closed_real t
    rcases hsep with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact line_in_interface_of_open_cover hU hsub hs ht h₁ h₂
    · rw [Set.inter_comm (realization s) (realization t)]
      exact line_in_interface_of_open_cover hU (by simpa only [Set.union_comm] using hsub)
        ht hs h₂ h₁
  let f := (Axis.along a).coord
  have hf : f p ∈ interior (f '' segment ℝ p q) := by
    apply mem_interior.mpr
    refine ⟨Axis.onLine a k ⁻¹' U, ?_, hU.preimage (Axis.continuous_onLine a k), ?_⟩
    · intro w hw
      refine ⟨Axis.onLine a k w, ?_, Axis.along_onLine a k w⟩
      rw [← hseg]
      exact hline ⟨hw, Axis.onLine_mem a k w⟩
    · change Axis.onLine a k ((Axis.along a).coord p) ∈ U
      rw [Axis.onLine_along hpLine]
      exact ⟨hp, hpu⟩
  obtain ⟨⟨l, ⟨z, hz, rfl⟩, hlt⟩, ⟨r, ⟨w, hw, rfl⟩, hgt⟩⟩ := exists_along_sides hf
  rcases le_total (f p) (f q) with hpq | hqp
  · obtain ⟨b, c, _, hc, hbc, rfl⟩ := hz
    change (Axis.along a).coord (b • p + c • q) < f p at hlt
    rw [Axis.coord_combo (Axis.along a)] at hlt
    exact (not_lt_of_ge (show f p ≤ b * f p + c * f q by
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hpq), congrArg (fun v : ℝ => v * f p) hbc])) hlt
  · obtain ⟨b, c, _, hc, hbc, rfl⟩ := hw
    change f p < (Axis.along a).coord (b • p + c • q) at hgt
    rw [Axis.coord_combo (Axis.along a)] at hgt
    exact (not_lt_of_ge (show b * f p + c * f q ≤ f p by
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hqp), congrArg (fun v : ℝ => v * f p) hbc])) hgt

private theorem boundary_contact_eq_chord {B : Bounds} {a : Axis} {k : ℤ} {p q z : Plane}
    (hp : p ∈ a.line k) (hq : q ∈ a.line k)
    (hz : z ∈ segment ℝ p q)
    (hzi : z ∈ interior B.region) (hpb : p ∉ interior B.region) (hqb : q ∉ interior B.region) :
    B.region ∩ a.line k ⊆ segment ℝ p q := by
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
  have hstrict_combo {w : Plane} (hw : w ∈ B.region) {s t : ℝ}
      (hs' : 0 < s) (ht' : 0 < t) (hst : s + t = 1) :
      s • z + t • w ∈ interior B.region := by
    apply B.convex.openSegment_interior_self_subset_interior hzi hw
    exact ⟨s,t,hs',ht',hst,rfl⟩
  intro w ⟨hw,hwline⟩
  have restrict {u : Plane} (hu : u ∈ a.line k) (hub : u ∉ interior B.region)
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

def HasInteriorTriple (B : Bounds) (p : Pieces) : Prop :=
  ∃ z ∈ interior B.region, ∀ i : Fin 3, z ∈ Interfaces.piece p i

private theorem interior_pair_contact {B : Bounds} {p : Pieces} (hp : Partitions B p) :
    ∃ (σ : Equiv.Perm (Fin 3)) (z : Plane), z ∈ interior B.region ∧
      z ∈ Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1) ∧ ¬ IsLatticePoint z := by
  have hcover := perm_cover hp (Equiv.refl (Fin 3))
  let S := Interfaces.piece p 0
  let T := Interfaces.piece p 1 ∪ Interfaces.piece p 2
  have hcov : interior B.region ⊆ S ∪ T := by
    rw [← union_assoc]
    exact interior_subset.trans hcover.ge
  obtain ⟨c,hc⟩ := cells_nonempty hp 0
  obtain ⟨d,hd⟩ := cells_nonempty hp 1
  have hs : (interior B.region ∩ Tᶜ).Nonempty :=
    ⟨c.center,center_strict_bounds hc (piece_subset_bounds hp 0), fun h =>
      h.elim (center_exclusive hc (cells_disjoint hp (by decide : (0 : Fin 3) ≠ 1)))
        (center_exclusive hc (cells_disjoint hp (by decide : (0 : Fin 3) ≠ 2)))⟩
  have ht : (interior B.region ∩ Sᶜ).Nonempty :=
    ⟨d.center,center_strict_bounds hd (piece_subset_bounds hp 1),
      center_exclusive hd (cells_disjoint hp (by decide : (1 : Fin 3) ≠ 0))⟩
  obtain ⟨z,hzh,⟨hz₀,hzt⟩,hzl⟩ := contact_in_open (B.convex.interior) isOpen_interior
    (closed_real (cells p 0)) ((closed_real (cells p 1)).union (closed_real (cells p 2))) hcov hs ht
  rcases hzt with hz₁ | hz₂
  · exact ⟨Equiv.refl _, z, hzh, ⟨hz₀,hz₁⟩, hzl⟩
  · exact ⟨Equiv.swap 1 2, z, hzh, ⟨hz₀,hz₂⟩, hzl⟩

/-- A partition with no interior triple point is cut by two lattice chords. -/
theorem twoChord_of_noInteriorTriple {B : Bounds} {p : Pieces}
    (hp : Partitions B p) (htr : ¬ HasInteriorTriple B p) : TwoChordForm B p := by
  obtain ⟨σ,z,hzh,hz,hzl⟩ := interior_pair_contact hp
  rcases flat_interface (cells_disjoint hp (ne_perm (by decide : (0 : Fin 3) ≠ 1)))
    (piece_convex hp (σ 0)) (piece_convex hp (σ 1)) with hempty | hpoint | hseg
  · change Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1) = ∅ at hempty
    rw [hempty] at hz
    exact hz.elim
  · obtain ⟨v,hv,he⟩ := hpoint
    change Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1) = {v} at he
    rw [he] at hz
    exact (hzl (mem_singleton_iff.mp hz ▸ hv)).elim
  · obtain ⟨a,k,v,w,_,_,_,hv,hw,hs,hsep⟩ := hseg
    change Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1) = segment ℝ v w at hs
    have hboundary {x y : Plane} (hx : x ∈ a.line k)
        (hs' : Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1) = segment ℝ x y) :
        x ∉ interior B.region := by
      intro hxh
      apply htr
      have hx₀₁ : x ∈ Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1) := hs'.symm ▸ left_mem_segment ℝ x y
      have hx₂ : x ∈ Interfaces.piece p (σ 2) :=
        bounds_interface_endpoint (perm_cover hp σ) hxh hx hs' hsep
      refine ⟨x,hxh,fun i => ?_⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      fin_cases j
      · exact hx₀₁.1
      · exact hx₀₁.2
      · exact hx₂
    have hchord : B.region ∩ a.line k ⊆ Interfaces.piece p (σ 0) ∩ Interfaces.piece p (σ 1) := by
      rw [hs]
      exact boundary_contact_eq_chord hv hw (hs ▸ hz) hzh
        (hboundary hv hs) (hboundary hw (hs.trans (segment_symm ℝ v w)))
    rcases hsep with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact twoChord_of_full_interface hp σ (b := false) h₀ h₁ hchord
    · exact twoChord_of_full_interface hp σ (b := true) h₀ h₁ hchord

end D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeBounds
