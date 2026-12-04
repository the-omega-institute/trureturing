/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal degrees force an isotropic trade on nine points to be empty. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-!
# Equal degrees force an isotropic trade on nine points to be empty
-/

section
open scoped BigOperators

namespace Kurz42

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem add_self₂ (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- A projective line over the binary field, represented by its three nonzero vectors. -/
structure IsLine [DecidableEq V] (l : Finset V) : Prop where
  card : l.card = 3
  zero_not_mem : 0 ∉ l
  add_mem : ∀ ⦃x y⦄, x ∈ l → y ∈ l → x ≠ y → x + y ∈ l

section Lines
variable [DecidableEq V]

omit [Module (ZMod 2) V] in
theorem IsLine.eq_triple {l : Finset V} (hl : IsLine l)
    {x y : V} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    l = {x, y, x + y} := by
  have nx : x ≠ 0 := fun h => hl.zero_not_mem (h ▸ hx)
  have ny : y ≠ 0 := fun h => hl.zero_not_mem (h ▸ hy)
  have hxz : x ≠ x + y := fun h => ny (by simpa using (add_left_cancel (show x + y = x + 0 by simpa using h.symm)))
  have hyz : y ≠ x + y := fun h => nx (by simpa using (add_right_cancel (show x + y = 0 + y by simpa using h.symm)))
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hx, hy, hl.add_mem hx hy hxy⟩
  · rw [hl.card]
    simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]

omit [Module (ZMod 2) V] in
theorem IsLine.eq_of_two {l m : Finset V} (hl : IsLine l) (hm : IsLine m)
    {x y : V} (hx : x ∈ l) (hy : y ∈ l) (hx' : x ∈ m) (hy' : y ∈ m) (hxy : x ≠ y) :
    l = m :=
  (hl.eq_triple hx hy hxy).trans (hm.eq_triple hx' hy' hxy).symm

omit [Module (ZMod 2) V] in
theorem IsLine.exists_ne {l : Finset V} (hl : IsLine l) (p : V) :
    ∃ q ∈ l, q ≠ p := by
  have h : 1 < l.card := by rw [hl.card]; decide
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  by_cases hxp : x = p
  · exact ⟨y, hy, fun hyp => hxy (hxp.trans hyp.symm)⟩
  · exact ⟨x, hx, hxp⟩

/-- Incidence degree in a finite collection of distinct lines. -/
def degree (L : Finset (Finset V)) (x : V) : ℕ := (L.filter (x ∈ ·)).card

omit [Module (ZMod 2) V] in
private theorem card_lines_mul_three {L : Finset (Finset V)}
    (hL : ∀ l ∈ L, IsLine l) {S : Finset V} (hS : ∀ l ∈ L, l ⊆ S) :
    (∑ x ∈ S, degree L x) = L.card * 3 := by
  have hsum : (∑ x ∈ S, degree L x) = ∑ x ∈ S, ∑ l ∈ L, if x ∈ l then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [degree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hsum, Finset.sum_comm, show L.card * 3 = ∑ _ ∈ L, (3 : ℕ) by simp]
  apply Finset.sum_congr rfl
  intro l hl
  rw [← Finset.sum_filter]
  have h : S.filter (· ∈ l) = l := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hS l hl hx
  rw [h, ← Finset.card_eq_sum_ones, (hL l hl).card]

omit [AddCommGroup V] [Module (ZMod 2) V] in
/-- The total sum of a point weight over all the lines is determined by the point degrees. -/
private theorem sum_line_weights {R : Type*} [Semiring R] (q : V → R)
    (L : Finset (Finset V)) (S : Finset V) (hS : ∀ l ∈ L, l ⊆ S) :
    ∑ l ∈ L, ∑ x ∈ l, q x = ∑ x ∈ S, (degree L x : R) * q x := by
  classical
  calc
    _ = ∑ l ∈ L, ∑ x ∈ S, if x ∈ l then q x else 0 := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hS l hl h, h⟩, And.right⟩
    _ = ∑ x ∈ S, ∑ l ∈ L, if x ∈ l then q x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp [degree]

omit [Module (ZMod 2) V] in
/-- On a three-point binary line the sum of a quadratic refinement equals its polar value. -/
theorem IsLine.sum_refinement {l : Finset V} (hl : IsLine l)
    {q : V → ZMod 2} {b : V → V → ZMod 2}
    (hpolar : ∀ x y, q (x + y) = q x + q y + b x y)
    {x y : V} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    ∑ z ∈ l, q z = b x y := by
  have nx : x ≠ 0 := fun h => hl.zero_not_mem (h ▸ hx)
  have ny : y ≠ 0 := fun h => hl.zero_not_mem (h ▸ hy)
  have hxz : x ≠ x + y := fun h => ny (by simpa using (add_left_cancel (show x + y = x + 0 by simpa using h.symm)))
  have hyz : y ≠ x + y := fun h => nx (by simpa using (add_right_cancel (show x + y = 0 + y by simpa using h.symm)))
  rw [hl.eq_triple hx hy hxy]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hxy, hxz, hyz,
    or_self, not_false_eq_true, Finset.sum_singleton]
  rw [hpolar]
  calc
    _ = (q x + q x) + (q y + q y) + b x y := by abel
    _ = _ := by rw [add_self₂, add_self₂, add_zero, zero_add]

omit [DecidableEq V] in
private theorem quotient_eq_iff (p x y : V) :
    (Submodule.span (ZMod 2) {p}).mkQ x = (Submodule.span (ZMod 2) {p}).mkQ y ↔
      x = y ∨ x = y + p := by
  let f := (Submodule.span (ZMod 2) {p}).mkQ
  change f x = f y ↔ _
  have h : f (x - y) = 0 ↔ x - y = 0 ∨ x - y = p := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      have : a = (0 : ZMod 2) ∨ a = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a
      rcases this with rfl | rfl
      · exact Or.inl (by simpa using ha.symm)
      · exact Or.inr (by simpa using ha.symm)
    · rintro (he | he)
      · exact ⟨0, by simpa using he.symm⟩
      · exact ⟨1, by simpa using he.symm⟩
  simpa only [map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm p y, zero_add] using h

private theorem IsLine.quotient_image {l : Finset V} (hl : IsLine l) {p : V}
    (hp : p ∉ l) :
    (by classical exact IsLine (l.image (Submodule.span (ZMod 2) {p}).mkQ)) := by
  classical
  let f := (Submodule.span (ZMod 2) {p}).mkQ
  change IsLine (l.image f)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hl.card]
    intro x hx y hy he
    rcases (quotient_eq_iff p x y).mp he with h | h
    · exact h
    · by_contra hne
      apply hp
      have hsum : x + y = p := by rw [h, add_comm y p, add_assoc, add_self₂, add_zero]
      rw [← hsum]
      exact hl.add_mem hx hy hne
  · intro h
    obtain ⟨x, hx, hzero⟩ := Finset.mem_image.mp h
    have hh : f x = f 0 := by simpa using hzero
    rcases (quotient_eq_iff p x 0).mp hh with rfl | he
    · exact hl.zero_not_mem hx
    · rw [zero_add] at he
      exact hp (he ▸ hx)
  · intro u v hu hv hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rw [← map_add]
    exact Finset.mem_image.mpr ⟨x + y, hl.add_mem hx hy (fun he => hne (congrArg f he)), rfl⟩

/-- In a disjoint binary line trade supported on at most nine points, every degree is at most one. -/
private theorem degree_le_one {U W : Finset (Finset V)} {S : Finset V}
    (hS : S.card ≤ 9) (hU : ∀ l ∈ U, IsLine l ∧ l ⊆ S)
    (hW : ∀ l ∈ W, IsLine l ∧ l ⊆ S)
    (hdisj : Disjoint U W) (hdeg : ∀ x, degree U x = degree W x) :
    ∀ p, degree U p ≤ 1 := by
  classical
  intro p
  by_contra! hp
  let P := (U ∪ W).filter (p ∈ ·)
  have hP {l : Finset V} (hl : l ∈ P) : (l ∈ U ∨ l ∈ W) ∧ p ∈ l := by
    simpa [P] using hl
  have hline {l : Finset V} (hl : l ∈ U ∨ l ∈ W) : IsLine l ∧ l ⊆ S :=
    hl.elim (hU l) (hW l)
  have hpcard : P.card = degree U p + degree W p := by
    change ((U ∪ W).filter (p ∈ ·)).card = _
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset (p ∈ ·) U) (Finset.filter_subset (p ∈ ·) W))]
    rfl
  have hp4 : 4 ≤ P.card := by rw [hpcard, ← hdeg]; omega
  have hpS : p ∈ S := by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    exact (hline (hP hl).1).2 (hP hl).2
  have hsub : P.biUnion (·.erase p) ⊆ S.erase p := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hxl
    exact Finset.mem_erase.mpr ⟨hne, (hline (hP hl).1).2 hm⟩
  have hpair : (P : Set (Finset V)).PairwiseDisjoint (·.erase p) := by
    intro l hl m hm hne
    refine Finset.disjoint_left.mpr (fun x hx hy => hne ?_)
    have hxl := Finset.mem_erase.mp hx
    have hxm := Finset.mem_erase.mp hy
    exact (hline (hP hl).1).1.eq_of_two (hline (hP hm).1).1 hxl.2 (hP hl).2
      hxm.2 (hP hm).2 hxl.1
  have htotal : (P.biUnion (·.erase p)).card = P.card * 2 := by
    rw [Finset.card_biUnion hpair]
    calc
      _ = ∑ _ ∈ P, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.card_erase_of_mem (hP hl).2, (hline (hP hl).1).1.card]
      _ = _ := by simp
  have hbound := Finset.card_le_card hsub
  rw [htotal, Finset.card_erase_of_mem hpS] at hbound
  have hP4 : P.card = 4 := by omega
  have hcover : P.biUnion (·.erase p) = S.erase p := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [htotal, hP4, Finset.card_erase_of_mem hpS]
    omega
  let f := (Submodule.span (ZMod 2) {p}).mkQ
  let Q := (S.erase p).image f
  have hqcover : Q = P.biUnion (fun l => (l.erase p).image f) := by
    change (S.erase p).image f = _
    rw [← hcover]
    ext z
    simp only [Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, ⟨l, hl, hxl⟩, rfl⟩
      exact ⟨l, hl, x, hxl, rfl⟩
    · rintro ⟨l, hl, x, hxl, rfl⟩
      exact ⟨x, ⟨l, hl, hxl⟩, rfl⟩
  have hdir {l : Finset V} (hl : l ∈ P) : ∃ x ∈ l, x ≠ p ∧
      (l.erase p).image f = {f x} := by
    have hll := (hline (hP hl).1).1
    obtain ⟨x, hx, hxp⟩ := hll.exists_ne p
    refine ⟨x, hx, hxp, ?_⟩
    have hf : f (x + p) = f x := (quotient_eq_iff p (x + p) x).mpr (Or.inr rfl)
    rw [hll.eq_triple hx (hP hl).2 hxp]
    ext z
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, ⟨hne, rfl | rfl | rfl⟩, rfl⟩
      · rfl
      · contradiction
      · exact hf
    · intro hz
      exact ⟨x, ⟨hxp, Or.inl rfl⟩, hz.symm⟩
  have hqpair : (P : Set (Finset V)).PairwiseDisjoint (fun l => (l.erase p).image f) := by
    intro l hl m hm hne
    obtain ⟨x, hx, hxp, hex⟩ := hdir hl
    obtain ⟨y, hy, hyp, hey⟩ := hdir hm
    change Disjoint ((l.erase p).image f) ((m.erase p).image f)
    rw [hex, hey, Finset.disjoint_singleton]
    intro he
    apply hne
    have hyl : y ∈ l := by
      rcases (quotient_eq_iff p y x).mp he.symm with rfl | hyx
      · exact hx
      · rw [hyx]
        exact (hline (hP hl).1).1.add_mem hx (hP hl).2 hxp
    exact (hline (hP hl).1).1.eq_of_two (hline (hP hm).1).1 hyl (hP hl).2
      hy (hP hm).2 hyp
  have hQ4 : Q.card = 4 := by
    rw [hqcover, Finset.card_biUnion hqpair, ← hP4]
    calc
      _ = ∑ _ ∈ P, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro l hl
        obtain ⟨x, _, _, hx⟩ := hdir hl
        rw [hx, Finset.card_singleton]
      _ = _ := by simp
  have hexists (x : V) (hx : x ∈ S.erase p) :
      ∃ m, IsLine m ∧ m ⊆ S ∧ x ∈ m ∧ p ∉ m := by
    have hh := hx
    rw [← hcover, Finset.mem_biUnion] at hh
    obtain ⟨l, hl, hxl⟩ := hh
    have hn := Finset.mem_erase.mp hxl
    have hop {A B : Finset (Finset V)} (hAB : Disjoint A B)
        (heq : degree A x = degree B x) (hla : l ∈ A)
        (hb : ∀ m ∈ B, IsLine m ∧ m ⊆ S) :
        ∃ m, IsLine m ∧ m ⊆ S ∧ x ∈ m ∧ p ∉ m := by
      have hpos : 0 < degree A x := Finset.card_pos.mpr
        ⟨l, Finset.mem_filter.mpr ⟨hla, hn.2⟩⟩
      rw [heq] at hpos
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
      obtain ⟨hmb, hxm⟩ := Finset.mem_filter.mp hm
      refine ⟨m, (hb m hmb).1, (hb m hmb).2, hxm, ?_⟩
      intro hpm
      have he := (hline (hP hl).1).1.eq_of_two (hb m hmb).1 hn.2 (hP hl).2
        hxm hpm hn.1
      exact Finset.disjoint_left.mp hAB hla (he ▸ hmb)
    rcases (hP hl).1 with hu | hw
    · exact hop hdisj (hdeg x) hu hW
    · exact hop hdisj.symm (hdeg x).symm hw hU
  have hgeom (z) (hz : z ∈ Q) :
      ∃ l, IsLine l ∧ l ⊆ Q ∧ z ∈ l := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨m, hm, hms, hxm, hpm⟩ := hexists x hx
    refine ⟨m.image f, hm.quotient_image hpm, ?_, Finset.mem_image_of_mem f hxm⟩
    apply Finset.image_subset_image
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => hpm (h ▸ hy), hms hy⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨l, hl, hls, _⟩ := hgeom z hz
  have hsubset : Q ⊆ l := by
    intro v hv
    obtain ⟨m, hm, hms, hvm⟩ := hgeom v hv
    have hunion := Finset.card_le_card (Finset.union_subset hls hms)
    have hinter := Finset.card_union_add_card_inter l m
    rw [hQ4] at hunion
    rw [hl.card, hm.card] at hinter
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
      (show 1 < (l ∩ m).card by omega)
    have he := hl.eq_of_two hm (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy
    exact he ▸ hvm
  have hc := Finset.card_le_card hsubset
  rw [hQ4, hl.card] at hc
  omega

/-- A trade on at most nine points between isotropic and nonisotropic lines is empty. -/
private theorem no_small_trade {U W : Finset (Finset V)} {S : Finset V}
    {q : V → ZMod 2} {b : V → V → ZMod 2}
    (hpolar : ∀ x y, q (x + y) = q x + q y + b x y)
    (hS : S.card ≤ 9) (hU : ∀ l ∈ U, IsLine l ∧ l ⊆ S)
    (hW : ∀ l ∈ W, IsLine l ∧ l ⊆ S)
    (hdisj : Disjoint U W) (hdeg : ∀ x, degree U x = degree W x)
    (hiso : ∀ l ∈ U, ∀ x ∈ l, ∀ y ∈ l, x ≠ y → b x y = 0)
    (hnon : ∀ l ∈ W, ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ b x y = 1) :
    U = ∅ ∧ W = ∅ := by
  classical
  have hdegree (x : V) : degree W x ≤ 1 := hdeg x ▸ degree_le_one hS hU hW hdisj hdeg x
  have heqcard : U.card = W.card := by
    have hs := card_lines_mul_three (fun l hl => (hU l hl).1) (fun l hl => (hU l hl).2)
    simp_rw [hdeg, card_lines_mul_three (fun l hl => (hW l hl).1) (fun l hl => (hW l hl).2)] at hs
    omega
  have hsumU : ∑ l ∈ U, ∑ x ∈ l, q x = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have h := (hU l hl).1
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < l.card by rw [h.card]; decide)
    rw [h.sum_refinement hpolar hx hy hxy, hiso l hl x hx y hy hxy]
  have hsumW : ∑ l ∈ W, ∑ x ∈ l, q x = (W.card : ZMod 2) := by
    rw [show (W.card : ZMod 2) = ∑ _ ∈ W, (1 : ZMod 2) by simp]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨x, hx, y, hy, hxy, hb⟩ := hnon l hl
    rw [(hW l hl).1.sum_refinement hpolar hx hy hxy, hb]
  have hparity : (W.card : ZMod 2) = 0 := by
    rw [← hsumW, sum_line_weights q W S (fun l hl => (hW l hl).2),
      ← hsumU, sum_line_weights q U S (fun l hl => (hU l hl).2)]
    simp_rw [hdeg]
  by_cases he : U = ∅
  · exact ⟨he, Finset.card_eq_zero.mp (by simpa [he] using heqcard.symm)⟩
  exfalso
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hassign : ∀ x : l, ∃ m ∈ W, x.val ∈ m := by
    intro x
    have hd : 0 < degree U x.val := Finset.card_pos.mpr
      ⟨l, Finset.mem_filter.mpr ⟨hl, x.property⟩⟩
    rw [hdeg] at hd
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hd
    exact ⟨m, Finset.mem_filter.mp hm⟩
  choose assign hassign using hassign
  have hmin : 3 ≤ W.card := by
    have hinj : Function.Injective (fun x : l => (⟨assign x, (hassign x).1⟩ : W)) := by
      intro x y hexy
      by_contra hne
      have ha : assign x = assign y := congrArg Subtype.val hexy
      have hxy : x.val ≠ y.val := fun h => hne (Subtype.ext h)
      have hloc := (hU l hl).1.eq_of_two (hW (assign x) (hassign x).1).1
        x.property y.property (hassign x).2 (ha ▸ (hassign y).2) hxy
      exact Finset.disjoint_left.mp hdisj hl (hloc ▸ (hassign x).1)
    simpa [(hU l hl).1.card] using Fintype.card_le_of_injective _ hinj
  have hpair : (W : Set (Finset V)).PairwiseDisjoint id := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
    have hd := hdegree x
    exact hne (Finset.card_le_one.mp hd a (Finset.mem_filter.mpr ⟨ha, hx⟩)
      c (Finset.mem_filter.mpr ⟨hc, hy⟩))
  have hsub : W.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    exact (hW l hl).2 hxl
  have hcard : (W.biUnion id).card = W.card * 3 := by
    rw [Finset.card_biUnion hpair, show W.card * 3 = ∑ _ ∈ W, (3 : ℕ) by simp]
    exact Finset.sum_congr rfl (fun l hl => (hW l hl).1.card)
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  have hthree : W.card = 3 := by omega
  rw [hthree] at hparity
  exact (by decide : (3 : ZMod 2) ≠ 0) hparity

end Lines
end Kurz42
end

section
namespace Kurz42

abbrev Binary := ZMod 2
private abbrev Coordinates (n : ℕ) := Fin n → Binary

private theorem symm_of_alternating {V : Type*} [AddCommGroup V] [Module Binary V]
    {b : LinearMap.BilinForm Binary V} (hb : b.IsAlt) (x y : V) :
    b x y = b y x := by
  have hneg : -(b x y) = b x y :=
    neg_eq_of_add_eq_zero_left (add_self₂ (b x y))
  exact hneg.symm.trans (hb.neg_eq x y)

private def tailEmbedding (n : ℕ) : Coordinates n →ₗ[Binary] Coordinates (n + 1) where
  toFun x := Fin.cons (α := fun _ => Binary) 0 x
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem decompose {n : ℕ} (x : Coordinates (n + 1)) :
    x = x 0 • (Fin.cons 1 0 : Coordinates (n + 1)) + tailEmbedding n (Fin.tail x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [tailEmbedding, Fin.tail]

private theorem pullback_alt {M N : Type*} [AddCommGroup M] [Module Binary M]
    [AddCommGroup N] [Module Binary N] {b : LinearMap.BilinForm Binary N} (hb : b.IsAlt)
    (f : M →ₗ[Binary] N) : (b.compl₁₂ f f).IsAlt := by
  intro x
  exact hb.self_eq_zero (f x)

private theorem has_refinement_coords (n : ℕ) (b : LinearMap.BilinForm Binary (Coordinates n))
    (hb : b.IsAlt) :
    ∃ q : Coordinates n → Binary, q 0 = 0 ∧ ∀ x y, q (x + y) = q x + q y + b x y := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, rfl, fun x y => ?_⟩
    rw [Subsingleton.elim x y, hb.self_eq_zero]
    simp
  | succ n ih =>
    let e : Coordinates (n + 1) := Fin.cons 1 0
    let t := tailEmbedding n
    let bt := b.compl₁₂ t t
    obtain ⟨qt, hqt0, hqt⟩ := ih bt (pullback_alt hb t)
    refine ⟨fun x => qt (Fin.tail x) + x 0 * b e (t (Fin.tail x)), ?_, ?_⟩
    · change qt 0 + 0 * b e (t 0) = 0
      simp [hqt0]
    · intro x y
      have hx : x = x 0 • e + t (Fin.tail x) := decompose x
      have hy : y = y 0 • e + t (Fin.tail y) := decompose y
      have hxy : b x y = x 0 * b e (t (Fin.tail y)) + y 0 * b e (t (Fin.tail x)) +
          b (t (Fin.tail x)) (t (Fin.tail y)) := by
        conv_lhs => rw [hx, hy]
        simp only [LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hb.self_eq_zero, mul_zero, zero_add]
        rw [symm_of_alternating hb (t (Fin.tail x)) e]
        ring
      change qt (Fin.tail x + Fin.tail y) +
          (x 0 + y 0) * b e (t (Fin.tail x + Fin.tail y)) = _
      rw [hqt, hxy, map_add, map_add]
      change qt (Fin.tail x) + qt (Fin.tail y) +
          b (t (Fin.tail x)) (t (Fin.tail y)) +
          (x 0 + y 0) * (b e (t (Fin.tail x)) + b e (t (Fin.tail y))) = _
      rw [add_mul, mul_add, mul_add]
      ring

/-- Every alternating form on a finite-dimensional binary vector space has a
quadratic refinement. The construction adds the off-diagonal terms in basis order. -/
private theorem has_refinement {V : Type*} [AddCommGroup V] [Module Binary V] [Module.Finite Binary V]
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt) :
    ∃ q : V → Binary, q 0 = 0 ∧ ∀ x y, q (x + y) = q x + q y + b x y := by
  classical
  let e := (Module.finBasis Binary V).equivFun
  obtain ⟨q, hq0, hq⟩ := has_refinement_coords (Module.finrank Binary V)
    (b.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap) (pullback_alt hb _)
  refine ⟨fun x => q (e x), by simpa using hq0, fun x y => ?_⟩
  change q (e (x + y)) = q (e x) + q (e y) + b x y
  rw [map_add, hq]
  simp [LinearMap.compl₁₂_apply]

section Trace

variable {V : Type*} [AddCommGroup V] [Module Binary V] [Module.Finite Binary V]
variable [DecidableEq V]

omit [AddCommGroup V] [Module Binary V] [Module.Finite Binary V] in
private theorem degree_sdiff (A B : Finset (Finset V)) (x : V) :
    degree (A \ B) x = degree A x - ((A ∩ B).filter (x ∈ ·)).card := by
  have hh : (A \ B).filter (x ∈ ·) = A.filter (x ∈ ·) \ B.filter (x ∈ ·) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  unfold degree
  rw [hh, Finset.card_sdiff]
  congr 2
  ext l
  simp only [Finset.mem_filter, Finset.mem_inter]
  tauto

/-- Equal degrees force trace equality when the discrepancies are supported on
at most nine points, with opposite isotropy on the two sides. -/
theorem traces_eq {actual predicted : Finset (Finset V)} {nonfocal : Finset V}
    (b : LinearMap.BilinForm Binary V) (hb : b.IsAlt) (hn : nonfocal.card ≤ 9)
    (hpred : ∀ l ∈ predicted \ actual, IsLine l ∧ l ⊆ nonfocal)
    (hact : ∀ l ∈ actual \ predicted, IsLine l ∧ l ⊆ nonfocal)
    (hdeg : ∀ x, degree actual x = degree predicted x)
    (hiso : ∀ l ∈ predicted \ actual, ∀ x ∈ l, ∀ y ∈ l, x ≠ y → b x y = 0)
    (hnon : ∀ l ∈ actual \ predicted, ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ b x y = 1) :
    actual = predicted := by
  obtain ⟨q, _, hq⟩ := has_refinement b hb
  have hd : ∀ x, degree (predicted \ actual) x = degree (actual \ predicted) x := by
    intro x
    rw [degree_sdiff, degree_sdiff, hdeg, Finset.inter_comm]
  have hj : Disjoint (predicted \ actual) (actual \ predicted) := by
    refine Finset.disjoint_left.mpr (fun l hp ha => ?_)
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp ha).1
  obtain ⟨hp, ha⟩ := no_small_trade hq hn hpred hact hj hd hiso hnon
  exact le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp ha) (Finset.sdiff_eq_empty_iff_subset.mp hp)

end Trace

end Kurz42
end
