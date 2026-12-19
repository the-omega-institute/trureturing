/- GID: D5/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/LocatingColoring/Incidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Locating and neighbor-locating colorings of finite projective planes. -/

module

public import D5.S3.Geometry.FiniteGeometry.LocatingColoring.Pencils
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Finset.Max

/-! # Locating and neighbor-locating colorings of projective-plane incidence graphs -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.LocatingColoring

open Configuration Configuration.ProjectivePlane SimpleGraph

/-- The Levi graph of a point-line configuration. -/
@[expose] def incidenceGraph (P L : Type*) [Membership P L] : SimpleGraph (P ⊕ L) where
  Adj
    | .inl p, .inr l => p ∈ l
    | .inr l, .inl p => p ∈ l
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | m) <;> exact id⟩
  loopless := ⟨by rintro (p | l) <;> exact id⟩

variable {V A : Type*} {G : SimpleGraph V}

/-- The set of colors occurring among the neighbors of a vertex. -/
@[expose] def neighborColors (C : G.Coloring A) (v : V) : Set A :=
  {a | ∃ w, G.Adj v w ∧ C w = a}

/-- Vertices of the same color have different sets of neighbor colors. -/
@[expose] def NeighborLocating (C : G.Coloring A) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → C u = C v → neighborColors C u ≠ neighborColors C v

open Finset in
private noncomputable def fiberDistances [Fintype V] (C : G.Coloring A) (v : V) (a : A) :
    Finset ℕ := by
  classical
  exact (univ.filter (fun w => C w = a)).image (G.dist v)

/-- Minimum graph distance to the nonempty fiber of an occupied color. -/
noncomputable def colorDistance [Fintype V] (C : G.Coloring A) (v : V) (a : A)
    (ha : a ∈ Set.range C) : ℕ :=
  (fiberDistances C v a).min' (by
    classical
    obtain ⟨w, hw⟩ := ha
    exact ⟨G.dist v w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw⟩, rfl⟩⟩)

/-- For two distinct vertices of the same color, some occupied color class
has different minimum distances from the two vertices. -/
@[expose] def Locating [Fintype V] (C : G.Coloring A) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → C u = C v →
    ∃ (a : A) (ha : a ∈ Set.range C), colorDistance C u a ha ≠ colorDistance C v a ha

private theorem colorDistance_eq_one_iff [Fintype V] (hG : G.Connected) (C : G.Coloring A)
    {v : V} {a : A} (ha : a ∈ Set.range C) (hv : C v ≠ a) :
    colorDistance C v a ha = 1 ↔ a ∈ neighborColors C v := by
  classical
  have distances (d : ℕ) : d ∈ fiberDistances C v a ↔
      ∃ w, C w = a ∧ G.dist v w = d := by
    simp [fiberDistances]
  constructor
  · intro h
    have hmem := Finset.min'_mem (fiberDistances C v a) (by
      obtain ⟨w, hw⟩ := ha
      exact ⟨_, (distances _).mpr ⟨w, hw, rfl⟩⟩)
    obtain ⟨w, hw, hd⟩ := (distances _).mp hmem
    exact ⟨w, dist_eq_one_iff_adj.mp (hd.trans h), hw⟩
  · rintro ⟨w, hw, hc⟩
    apply le_antisymm
    · exact Finset.min'_le _ _ ((distances 1).mpr ⟨w, hc, dist_eq_one_iff_adj.mpr hw⟩)
    · apply Finset.le_min'
      intro d hd
      obtain ⟨t, ht, rfl⟩ := (distances d).mp hd
      exact hG.pos_dist_of_ne (fun h => hv (h ▸ ht))

/-- In a finite connected graph, a differing neighbor color gives a differing
distance to the corresponding occupied color class. -/
theorem locating_of_neighborLocating [Fintype V] (hG : G.Connected)
    {C : G.Coloring A} (hC : NeighborLocating C) : Locating C := by
  classical
  intro u v huv hsame
  have hsep : ∃ a, ¬ (a ∈ neighborColors C u ↔ a ∈ neighborColors C v) := by
    by_contra! hn
    exact hC huv hsame (Set.ext hn)
  obtain ⟨a, h⟩ := hsep
  have distinguish (x y : V) (hxy : C x = C y)
      (hx : a ∈ neighborColors C x) (hy : a ∉ neighborColors C y) :
      ∃ ha : a ∈ Set.range C, colorDistance C x a ha ≠ colorDistance C y a ha := by
    obtain ⟨w, hw, ha⟩ := hx
    have hx' := (C.valid hw).trans_eq ha
    have hy' := hxy ▸ hx'
    have ha' : a ∈ Set.range C := ⟨w, ha⟩
    exact ⟨ha', fun heq => hy ((colorDistance_eq_one_iff hG C ha' hy').mp
      (heq.symm.trans ((colorDistance_eq_one_iff hG C ha' hx').mpr ⟨w, hw, ha⟩)))⟩
  by_cases hu : a ∈ neighborColors C u
  · exact ⟨a, distinguish u v hsame hu (fun hv => h (iff_of_true hu hv))⟩
  · have hv : a ∈ neighborColors C v := by
      by_contra hn
      exact h (iff_of_false hu hn)
    obtain ⟨ha, hd⟩ := distinguish v u hsame.symm hv hu
    exact ⟨a, ha, hd.symm⟩

section Plane

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- A projective plane's incidence graph is connected via joining lines
and intersection points. -/
theorem incidence_connected : (incidenceGraph P L).Connected := by
  classical
  obtain ⟨_, p, _, _, l, _, _, _, _, hp, _, _⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  apply (connected_iff_exists_forall_reachable (G := incidenceGraph P L)).mpr
  refine ⟨Sum.inl p, ?_⟩
  rintro (x | m)
  · by_cases h : p = x
    · subst x
      exact Reachable.refl _
    · obtain ⟨n, ⟨hpn, hxn⟩, _⟩ := HasLines.existsUnique_line P L p x h
      exact (Adj.reachable (G := incidenceGraph P L) (u := Sum.inl p) (v := Sum.inr n)
        hpn).trans (Adj.reachable (G := incidenceGraph P L) (v := Sum.inl x) hxn)
  · have hr : (incidenceGraph P L).Reachable (Sum.inl p) (Sum.inr l) :=
      Adj.reachable (G := incidenceGraph P L) hp
    by_cases h : l = m
    · exact h ▸ hr
    · obtain ⟨x, ⟨hxl, hxm⟩, _⟩ := HasPoints.existsUnique_point P L l m h
      exact hr.trans ((Adj.reachable (G := incidenceGraph P L) (u := Sum.inr l) (v := Sum.inl x)
        hxl).trans (Adj.reachable (G := incidenceGraph P L) (v := Sum.inr m) hxm))

private def sideColoring {A : Type*} (cp : P → A) (cl : L → A) :
    (incidenceGraph P L).Coloring (A ⊕ A) :=
  Coloring.mk (Sum.map cp cl) (by
    rintro (p | l) (q | m) h
    · exact False.elim h
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact False.elim h)

private theorem sideColoring_neighborLocating {A : Type*} {cp : P → A} {cl : L → A}
    (hp : Function.Injective (lineColorProfile (P := P) cl))
    (hl : Function.Injective (lineColorProfile (P := Dual L) (L := Dual P) cp)) :
    NeighborLocating (sideColoring cp cl) := by
  rintro (p | l) (q | m) hne hsame hprofiles
  · apply hne
    congr 1
    apply hp (Set.ext fun a => ?_)
    have h := Set.ext_iff.mp hprofiles (Sum.inr a)
    change (∃ w, (incidenceGraph P L).Adj (.inl p) w ∧ Sum.map cp cl w = .inr a) ↔
      (∃ w, (incidenceGraph P L).Adj (.inl q) w ∧ Sum.map cp cl w = .inr a) at h
    simpa [Sum.exists, incidenceGraph, lineColorProfile] using h
  · exact Sum.inl_ne_inr hsame
  · exact Sum.inr_ne_inl hsame
  · apply hne
    congr 1
    apply hl (Set.ext fun a => ?_)
    change (∃ w : P, w ∈ l ∧ cp w = a) ↔ (∃ w : P, w ∈ m ∧ cp w = a)
    have h := Set.ext_iff.mp hprofiles (Sum.inl a)
    change (∃ w, (incidenceGraph P L).Adj (.inr l) w ∧ Sum.map cp cl w = .inl a) ↔
      (∃ w, (incidenceGraph P L).Adj (.inr m) w ∧ Sum.map cp cl w = .inl a) at h
    simpa [Sum.exists, incidenceGraph, lineColorProfile] using h

end Plane

private theorem linear_lt_pow {a b n : ℕ} (hbase : a * (b + 1) + 2 < 2 ^ b) (hn : b ≤ n) :
    a * (n + 1) + 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n _ ih =>
    have ha : a ≤ a * (n + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos n)
    calc
      _ = a * (n + 1) + 2 + a := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ < 2 ^ n * 2 := by omega
      _ = _ := (pow_succ _ _).symm

private theorem clog_succ_eq (q : ℕ) (hq : q ≠ 0) : Nat.clog 2 (q + 1) = Nat.log 2 q + 1 := by
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr
      (Nat.lt_pow_succ_log_self (by decide) q)
  · exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr
      (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hq))

/-- The same coloring witnesses the two bounds, counting only occupied colors. -/
theorem exists_locating_coloring {P L : Type*} [Membership P L] [ProjectivePlane P L]
    [Fintype P] [Fintype L] (hq : 33 ≤ order P L) :
    let q := order P L
    let h := Nat.clog 2 (q + 1)
    let A := Option (Fin (4 * h + 1) ⊕ Fin h)
    ∃ C : (incidenceGraph P L).Coloring (A ⊕ A),
      Locating C ∧ NeighborLocating C ∧
      Nat.card C.colorClasses ≤ 2 * (5 * h + 2) ∧ 2 * (5 * h + 2) < 2 * q ∧
      (256 ≤ q → Nat.card C.colorClasses ≤ 2 * (2 + 16 * h) ∧
        2 * (2 + 16 * h) < 2 * q) := by
  classical
  dsimp only
  let q := order P L
  let h := Nat.clog 2 (q + 1)
  have hlog := clog_succ_eq q (by omega)
  have hsmall : 5 * h + 2 < q := by
    by_cases hq' : q < 64
    · have hh : h ≤ 6 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
      omega
    · have hn : 6 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by omega)
      have hpow := linear_lt_pow (a := 5) (b := 6) (by decide) hn
      have hle := Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
      omega
  have hregistered (hq' : 256 ≤ q) : 16 * h + 2 < q := by
    have hn : 8 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by omega)
    have hpow := linear_lt_pow (a := 16) (b := 8) (by decide) hn
    have hle := Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
    omega
  have hc : 4 * h + 1 ≤ q + 1 := by omega
  have hs : h ≤ q := by omega
  have hw : q + 1 ≤ 2 ^ h := Nat.le_pow_clog (by decide) _
  obtain ⟨cl, hcl⟩ := exists_injective_lineColorProfile hc hs hw
  obtain ⟨cp, hcp⟩ := exists_injective_lineColorProfile (P := Dual L) (L := Dual P)
    (by rwa [ProjectivePlane.Dual.order]) (by rwa [ProjectivePlane.Dual.order])
    (by rwa [ProjectivePlane.Dual.order])
  let C := sideColoring cp cl
  have hnl := sideColoring_neighborLocating hcl hcp
  have := C.colorClasses_finite
  let := Fintype.ofFinite C.colorClasses
  have hcard : Nat.card C.colorClasses ≤ 2 * (5 * h + 2) := by
    rw [Nat.card_eq_fintype_card]
    refine C.card_colorClasses_le.trans ?_
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  have hmono : 5 * h + 2 ≤ 2 + 16 * h := by omega
  refine ⟨C, locating_of_neighborLocating incidence_connected hnl, hnl, hcard,
    Nat.mul_lt_mul_of_pos_left hsmall (by decide), fun hq' => ⟨?_, ?_⟩⟩
  · exact hcard.trans (Nat.mul_le_mul_left 2 hmono)
  · have hlt := hregistered hq'
    rw [Nat.add_comm (16 * h) 2] at hlt
    exact Nat.mul_lt_mul_of_pos_left hlt (by decide)

end D5.S3.Geometry.FiniteGeometry.LocatingColoring
