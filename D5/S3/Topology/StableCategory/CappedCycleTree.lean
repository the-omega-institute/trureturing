/- GID: D5/S3/Topology/StableCategory/CappedCycleTree
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedCycleTree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Arbitrary tetrahedral gluings of capped cycles have stable category two. -/

import D5.S3.Topology.StableCategory.OrdinaryContiguityLift
import D5.S3.Topology.StableCategory.OrdinarySubdivisionTransfer
import D5.S3.Topology.GraphSubdivisionIntervals
import D5.S3.Topology.StableCategory.CappedConeAttachment
import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.CappedCycleSupport
import D5.S3.Topology.BarycentricBaseRigidity

/-! Categorical two-covers for finite trees of capped cycles. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CappedCycleRigidity

open CappedCycleSupport
open BarycentricBaseRigidity (MaximalFaceCriterion)
open BarycentricGraphDistance (Face)

open private mem_centres mem_coreFacet mem_capFacet
  from D5.S3.Topology.StableCategory.CappedCycleSupport

variable {n : ℕ}

private theorem inl_mem_centres (p : ZMod 3) : Sum.inl p ∈ centres n :=
  mem_centres.mpr ⟨p, rfl⟩

private theorem inr_not_mem_centres (x : ZMod n) : Sum.inr x ∉ centres n := by
  intro h
  obtain ⟨_, h⟩ := mem_centres.mp h
  cases h

private theorem residueCentre_hits_three {h3 : 3 ∣ n} (x : ZMod n) (q : ZMod 3) :
    ∃ i : ZMod n, (i = x - 1 ∨ i = x ∨ i = x + 1) ∧
      residueCentre h3 i = Sum.inl q := by
  let r := ZMod.castHom h3 (ZMod 3)
  have small (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
    have h := t.val_lt
    have hval := ZMod.natCast_zmod_val t
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with hz | ho | ht
    · exact .inl (by simpa [hz] using hval.symm)
    · exact .inr (.inl (by simpa [ho] using hval.symm))
    · exact .inr (.inr (by simpa [ht] using hval.symm))
  have minus : r (x - 1) = r x - 1 := by rw [map_sub, map_one]
  have plus : r (x + 1) = r x + 1 := by rw [map_add, map_one]
  rcases small (q - r x) with h | h | h
  · refine ⟨x, .inr (.inl rfl), congrArg Sum.inl ?_⟩
    exact (sub_eq_zero.mp h).symm
  · refine ⟨x + 1, .inr (.inr rfl), congrArg Sum.inl ?_⟩
    rw [plus, add_comm]
    exact (sub_eq_iff_eq_add.mp h).symm
  · refine ⟨x - 1, .inl rfl, congrArg Sum.inl ?_⟩
    rw [minus, sub_eq_add_neg, add_comm]
    exact ((sub_eq_iff_eq_add.mp h).trans (congrArg (· + r x)
      (by decide : (2 : ZMod 3) = -1))).symm

private theorem card_centres : (centres n).card = 3 := by
  simp [centres]

private theorem small_cast_ne_zero (hn : 6 ≤ n) {k : ℕ}
    (hk : 0 < k) (hk2 : k ≤ 2) : (k : ZMod n) ≠ 0 :=
  fun h => (by omega : ¬ n ≤ k) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k n).mp h))

private theorem card_core [NeZero n] (hn : 6 ≤ n) (i : ZMod n) :
    (coreFacet i).card = 5 := by
  have hOne : (1 : ZMod n) ≠ 0 := by
    simpa only [Nat.cast_one] using (small_cast_ne_zero hn (by decide : 0 < 1) (by decide))
  have different : i ≠ i + 1 := fun h => hOne (add_left_cancel (h.symm.trans (add_zero i).symm))
  simp [coreFacet, Finset.card_insert_of_notMem, inr_not_mem_centres, different, card_centres]

private theorem card_cap [NeZero n] (hn : 6 ≤ n) {h3 : 3 ∣ n} (i : ZMod n) :
    (capFacet h3 i).card = 5 := by
  have hOne : (1 : ZMod n) ≠ 0 := by
    simpa only [Nat.cast_one] using (small_cast_ne_zero hn (by decide : 0 < 1) (by decide))
  have hTwo : (2 : ZMod n) ≠ 0 := small_cast_ne_zero hn (by decide : 0 < 2) (by decide)
  have different : i ≠ i + 1 := fun h => hOne (add_left_cancel (h.symm.trans (add_zero i).symm))
  have prev_ne : i - 1 ≠ i := fun h => hOne (sub_eq_self.mp h)
  have prev_ne_next : i - 1 ≠ i + 1 := by
    intro h
    have hi := congrArg (· + (1 : ZMod n)) h
    rw [sub_add_cancel, add_assoc, one_add_one_eq_two] at hi
    exact hTwo (add_left_cancel (hi.symm.trans (add_zero i).symm))
  have hr : residueCentre h3 i ∈ centres n := inl_mem_centres _
  simp [capFacet, Finset.card_insert_of_notMem, inr_not_mem_centres, different,
    prev_ne, prev_ne_next, Finset.card_erase_of_mem hr, card_centres]

/-- Any two distinct vertices can be separated by a generating five-vertex
facet that contains the first and avoids the second. -/
theorem exists_separating_facet {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {a b : Vertex n} (hab : a ≠ b) :
    ∃ F ∈ cappedCycle h3, F.card = 5 ∧ a ∈ F ∧ b ∉ F := by
  let : NeZero n := ⟨by omega⟩
  have hOne : (1 : ZMod n) ≠ 0 := by
    simpa only [Nat.cast_one] using (small_cast_ne_zero hn (by decide : 0 < 1) (by decide))
  have hTwo : (2 : ZMod n) ≠ 0 := small_cast_ne_zero hn (by decide : 0 < 2) (by decide)
  have mkCore (i : ZMod n) (ha : a ∈ coreFacet i) (hb : b ∉ coreFacet i) :
      ∃ F ∈ cappedCycle h3, F.card = 5 ∧ a ∈ F ∧ b ∉ F :=
    ⟨coreFacet i, ⟨⟨a, ha⟩, i, .inl (Finset.Subset.refl _)⟩, card_core hn i, ha, hb⟩
  have mkCap (i : ZMod n) (ha : a ∈ capFacet h3 i) (hb : b ∉ capFacet h3 i) :
      ∃ F ∈ cappedCycle h3, F.card = 5 ∧ a ∈ F ∧ b ∉ F :=
    ⟨capFacet h3 i, ⟨⟨a, ha⟩, i, .inr (Finset.Subset.refl _)⟩, card_cap hn i, ha, hb⟩
  rcases a with p | x
  · rcases b with q | y
    · obtain ⟨i, _, hi⟩ := residueCentre_hits_three (h3 := h3) 0 q
      refine mkCap i (mem_capFacet.mpr (.inr (.inr (.inr
        ⟨by rwa [hi], inl_mem_centres p⟩)))) ?_
      intro h
      simp [capFacet, hi] at h
    · have hleft : y ≠ y + 1 :=
        fun h => hOne (add_left_cancel (h.symm.trans (add_zero y).symm))
      have hright : y ≠ y + 1 + 1 := by
        rw [add_assoc, one_add_one_eq_two]
        exact fun h => hTwo (add_left_cancel (h.symm.trans (add_zero y).symm))
      refine mkCore (y + 1) (mem_coreFacet.mpr (.inr (.inr (inl_mem_centres p)))) ?_
      simp [coreFacet, hleft, hright, inr_not_mem_centres]
  · rcases b with q | y
    · obtain ⟨i, hi, hres⟩ := residueCentre_hits_three (h3 := h3) x q
      refine mkCap i ?_ ?_
      · rcases hi with rfl | rfl | rfl
        · exact mem_capFacet.mpr (.inr (.inr (.inl (by rw [sub_add_cancel]))))
        · exact mem_capFacet.mpr (.inr (.inl rfl))
        · exact mem_capFacet.mpr (.inl (by rw [add_sub_cancel_right]))
      · intro h
        simp [capFacet, hres] at h
    · have hxy : y ≠ x := fun h => hab (congrArg Sum.inr h.symm)
      by_cases hy : y = x + 1
      · have hne : x + 1 ≠ x - 1 := by
          intro h
          have hh := congrArg (· + (1 : ZMod n)) h
          rw [sub_add_cancel, add_assoc, one_add_one_eq_two] at hh
          exact hTwo (add_left_cancel (hh.trans (add_zero x).symm))
        refine mkCore (x - 1) (mem_coreFacet.mpr (.inr (.inl (by rw [sub_add_cancel])))) ?_
        rw [mem_coreFacet]
        simp [hy, hne, sub_add_cancel, hOne, inr_not_mem_centres]
      · exact mkCore x (mem_coreFacet.mpr (.inl rfl))
          (by simp [coreFacet, hxy, hy, inr_not_mem_centres])

/-- A capped-cycle subcomplex is rigid in every ambient complex whose faces
have at most five vertices. -/
theorem maximal_face_criterion {h3 : 3 ∣ n}
    {K : PreAbstractSimplicialComplex (Vertex n)} (hn : 6 ≤ n)
    (hsub : cappedCycle h3 ≤ K) (hcard : ∀ F ∈ K, F.card ≤ 5) :
    MaximalFaceCriterion K (cappedCycle h3) := by
  intro a w grow
  by_contra hne
  obtain ⟨F, hF, hfive, ha, hw⟩ :=
    exists_separating_facet (h3 := h3) hn (Ne.symm hne)
  let f : Face (cappedCycle h3) := ⟨F, hF⟩
  have hmax : IsMax f := by
    intro g hfg
    exact (Finset.eq_of_subset_of_card_le hfg (hfive ▸ hcard g.val (hsub g.property))).ge
  have hGrow : insert w F ∈ K := by
    convert grow f hmax ha using 3
  have hbig := hcard (insert w F) hGrow
  rw [Finset.card_insert_of_notMem hw, hfive] at hbig
  omega


private theorem bridge_of_tetrahedron {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {I : Finset (Vertex n)} (hI : I ∈ cappedCycle h3) (hiCard : I.card = 4) :
    ∃ (v b : Vertex n), v ∉ I ∧ b ∈ I ∧ b ∈ centres n ∧
      insert v I ∈ cappedCycle h3 := by
  let : NeZero n := ⟨by omega⟩
  have hcentre : ∃ b ∈ I, b ∈ centres n := by
    by_contra hno
    have miss : ∀ b ∈ I, b ∉ centres n := fun b hb hc => hno ⟨b, hb, hc⟩
    obtain ⟨_, i, hc | hc⟩ := hI
    · have hsub : I ⊆ ({Sum.inr i, Sum.inr (i + 1)} : Finset (Vertex n)) := by
        intro x hx
        rcases mem_coreFacet.mp (hc hx) with he | he | he
        · simp [he]
        · simp [he]
        · exact (miss x hx he).elim
      have h := Finset.card_le_card hsub
      have bound := Finset.card_insert_le (Sum.inr i)
        ({Sum.inr (i + 1)} : Finset (Vertex n))
      rw [hiCard] at h
      rw [Finset.card_singleton] at bound
      omega
    · have hsub : I ⊆ ({Sum.inr (i - 1), Sum.inr i, Sum.inr (i + 1)} :
          Finset (Vertex n)) := by
        intro x hx
        rcases mem_capFacet.mp (hc hx) with he | he | he | he
        · simp [he]
        · simp [he]
        · simp [he]
        · exact (miss x hx he.2).elim
      have h := Finset.card_le_card hsub
      have bound := Finset.card_insert_le (Sum.inr (i - 1))
        ({Sum.inr i, Sum.inr (i + 1)} : Finset (Vertex n))
      have pair := Finset.card_insert_le (Sum.inr i)
        ({Sum.inr (i + 1)} : Finset (Vertex n))
      rw [hiCard] at h
      rw [Finset.card_singleton] at pair
      omega
  obtain ⟨b, hbi, hbc⟩ := hcentre
  have big (F : Finset (Vertex n)) (hF : F ∈ cappedCycle h3) (cardF : F.card = 5)
      (hsub : I ⊆ F) :
      ∃ (v b : Vertex n), v ∉ I ∧ b ∈ I ∧ b ∈ centres n ∧
        insert v I ∈ cappedCycle h3 := by
    have hnon : ¬ F ⊆ I := by
      intro h
      have hc := Finset.card_le_card h
      rw [cardF, hiCard] at hc
      omega
    obtain ⟨v, hvF, hvI⟩ := Finset.not_subset.mp hnon
    exact ⟨v, b, hvI, hbi, hbc, (cappedCycle h3).isRelLowerSet_faces hF |>.2
      (Finset.insert_subset_iff.mpr ⟨hvF, hsub⟩) (Finset.insert_nonempty _ _)⟩
  obtain ⟨hne, i, hi | hi⟩ := hI
  · exact big _ ⟨hne.mono hi, i, .inl (Finset.Subset.refl _)⟩ (card_core hn i) hi
  · exact big _ ⟨hne.mono hi, i, .inr (Finset.Subset.refl _)⟩ (card_cap hn i) hi

end D5.S3.Topology.StableCategory.CappedCycleRigidity

namespace D5.S3.Topology.StableCategory.CapTipCofacet

open CappedCycleSupport
open BarycentricGraphDistance (Face)

variable {n : ℕ}

private theorem offsets_of_tips (hn : 6 ≤ n) {s c : ZMod n} {a b : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2)
    (left : c - 1 = s + (a : ZMod n)) (right : c + 1 = s + (b : ZMod n)) :
    a = 0 ∧ b = 2 ∧ c = s + 1 := by
  let : NeZero n := ⟨by omega⟩
  have he : s + (a : ZMod n) + 2 = s + (b : ZMod n) := by
    rw [← left, ← right, ← one_add_one_eq_two, ← add_assoc, sub_add_cancel]
  have hcast : ((a + 2 : ℕ) : ZMod n) = (b : ZMod n) :=
    add_left_cancel (by simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc] using he)
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (show a + 2 < n by omega),
    ZMod.val_natCast_of_lt (show b < n by omega)] at hval
  have ha0 : a = 0 := by omega
  have hb2 : b = 2 := by omega
  rw [ha0, Nat.cast_zero, add_zero] at left
  exact ⟨ha0, hb2, by rw [← left, sub_add_cancel]⟩

private theorem core_offset {i x : ZMod n} (h : Sum.inr x ∈ coreFacet i) :
    ∃ a : ℕ, a ≤ 1 ∧ x = i + (a : ZMod n) := by
  simp only [coreFacet, Finset.mem_insert] at h
  rcases h with h | h | h
  · exact ⟨0, by decide, by simpa only [Nat.cast_zero, add_zero] using Sum.inr.inj h⟩
  · exact ⟨1, by decide, by simpa only [Nat.cast_one] using Sum.inr.inj h⟩
  · simp [centres] at h

private theorem cap_offset {h3 : 3 ∣ n} {i x : ZMod n}
    (h : Sum.inr x ∈ capFacet h3 i) : ∃ a : ℕ, a ≤ 2 ∧ x = i - 1 + (a : ZMod n) := by
  simp only [capFacet, Finset.mem_insert, Finset.mem_erase] at h
  rcases h with h | h | h | h
  · exact ⟨0, by decide, by simpa only [Nat.cast_zero, add_zero] using Sum.inr.inj h⟩
  · exact ⟨1, by decide, by simpa only [Nat.cast_one, sub_add_cancel] using Sum.inr.inj h⟩
  · refine ⟨2, by decide, ?_⟩
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← add_assoc, sub_add_cancel]
    exact Sum.inr.inj h
  · simp [centres] at h

/-- Every face containing the two tips of a cap lies in that cap. The
assumption on the cycle length prevents reversed cyclic offsets. -/
theorem face_subset_cap_of_tips {h3 : 3 ∣ n} (hn : 6 ≤ n) {c : ZMod n}
    {F : Finset (Vertex n)} (hF : F ∈ cappedCycle h3)
    (left : Sum.inr (c - 1) ∈ F) (right : Sum.inr (c + 1) ∈ F) :
    F ⊆ capFacet h3 c := by
  obtain ⟨_, i, hcore | hcap⟩ := hF
  · obtain ⟨a, ha, hal⟩ := core_offset (hcore left)
    obtain ⟨b, hb, hbr⟩ := core_offset (hcore right)
    have h := (offsets_of_tips hn (ha.trans (by decide : 1 ≤ 2))
      (hb.trans (by decide : 1 ≤ 2)) hal hbr).2.1
    omega
  · obtain ⟨a, ha, hal⟩ := cap_offset (hcap left)
    obtain ⟨b, hb, hbr⟩ := cap_offset (hcap right)
    have hi := (offsets_of_tips hn ha hb hal hbr).2.2
    rw [sub_add_cancel] at hi
    simpa only [hi] using hcap

/-- The opposite-tip edges have unique maximal cofacets in the capped
cycle, and the unique cofacet is given explicitly. -/
theorem tip_edge_unique_cofacet {h3 : 3 ∣ n} (hn : 6 ≤ n) (c : ZMod n) :
    ∃! F : Face (cappedCycle h3), IsMax F ∧
      Sum.inr (c - 1) ∈ F.val ∧ Sum.inr (c + 1) ∈ F.val := by
  have left : Sum.inr (c - 1) ∈ capFacet h3 c := by simp [capFacet]
  have right : Sum.inr (c + 1) ∈ capFacet h3 c := by simp [capFacet]
  let cap : Face (cappedCycle h3) :=
    ⟨capFacet h3 c, ⟨⟨_, left⟩, c, .inr (Finset.Subset.refl _)⟩⟩
  have capMax : IsMax cap := fun F h =>
    face_subset_cap_of_tips hn F.property (h left) (h right)
  refine ⟨cap, ⟨capMax, left, right⟩, ?_⟩
  intro F h
  have hle : F ≤ cap := face_subset_cap_of_tips hn F.property h.2.1 h.2.2
  exact le_antisymm hle (h.1 hle)

end D5.S3.Topology.StableCategory.CapTipCofacet


namespace D5.S3.Topology.StableCategory.CappedCycleGeometry

open CappedCycleSupport
open CappedCycleRigidity (card_cap bridge_of_tetrahedron)
open CapTipCofacet (face_subset_cap_of_tips cap_offset offsets_of_tips)
open private mem_coreFacet restrictedCap_subset_core from
  D5.S3.Topology.StableCategory.CappedCycleSupport

variable {n : ℕ}

/-- The uncapped core generated by the consecutive link-edge facets. -/
def cycleCore (n : ℕ) : PreAbstractSimplicialComplex (Vertex n) where
  faces := {F | F.Nonempty ∧ ∃ i : ZMod n, F ⊆ coreFacet i}
  isRelLowerSet_faces := by
    rintro F ⟨hne, i, hF⟩
    exact ⟨hne, fun _ h hne => ⟨hne, i, h.trans hF⟩⟩

theorem cycleCore_le_capped {h3 : 3 ∣ n} : cycleCore n ≤ cappedCycle h3 := by
  rintro F ⟨hne, i, hF⟩
  exact ⟨hne, i, Or.inl hF⟩

theorem singleton_mem_core (x : Vertex n) : ({x} : Finset (Vertex n)) ∈ cycleCore n := by
  refine ⟨Finset.singleton_nonempty _, ?_⟩
  cases x with
  | inl p =>
    exact ⟨0, Finset.singleton_subset_iff.mpr (mem_coreFacet.mpr
      (Or.inr (Or.inr (CappedCycleRigidity.inl_mem_centres p))))⟩
  | inr i => exact ⟨i, Finset.singleton_subset_iff.mpr (mem_coreFacet.mpr (Or.inl rfl))⟩

theorem insert_centre_mem_core {b : Vertex n} (hb : b ∈ centres n)
    {F : Finset (Vertex n)} (hF : F ∈ cycleCore n) : insert b F ∈ cycleCore n := by
  obtain ⟨hne, i, hsub⟩ := hF
  exact ⟨Finset.insert_nonempty _ _, i,
    Finset.insert_subset_iff.mpr ⟨mem_coreFacet.mpr (Or.inr (Or.inr hb)), hsub⟩⟩

/-- The opposite-link edge that uniquely labels a cap. -/
def tipEdge (i : ZMod n) : Finset (Vertex n) :=
  {Sum.inr (i - 1), Sum.inr (i + 1)}

theorem tipEdge_subset_cap (h3 : 3 ∣ n) (i : ZMod n) : tipEdge i ⊆ capFacet h3 i := by
  intro x hx
  simp only [tipEdge, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [capFacet]

theorem capFacet_mem (h3 : 3 ∣ n) (i : ZMod n) : capFacet h3 i ∈ cappedCycle h3 :=
  ⟨Finset.insert_nonempty _ _, i, Or.inr (Finset.Subset.refl _)⟩

theorem tipEdge_mem (h3 : 3 ∣ n) (i : ZMod n) : tipEdge i ∈ cappedCycle h3 :=
  ⟨Finset.insert_nonempty _ _, i, Or.inr (tipEdge_subset_cap h3 i)⟩

/-- Every face outside the core contains a tip edge and lies in its cap. -/
theorem outside_core_has_tipEdge {h3 : 3 ∣ n} {F : Finset (Vertex n)}
    (hF : F ∈ cappedCycle h3) (hn : F ∉ cycleCore n) :
    ∃ i, tipEdge i ⊆ F ∧ F ⊆ capFacet h3 i := by
  obtain ⟨hne, i, hcore | hcap⟩ := hF
  · exact (hn ⟨hne, i, hcore⟩).elim
  · refine ⟨i, ?_, hcap⟩
    have both : Sum.inr (i - 1) ∈ F ∧ Sum.inr (i + 1) ∈ F := by
      by_contra h
      have miss : Sum.inr (i - 1) ∉ F ∨ Sum.inr (i + 1) ∉ F := not_and_or.mp h
      exact hn ⟨hne, restrictedCap_subset_core (Finset.Subset.refl _) hcap miss⟩
    exact Finset.insert_subset_iff.mpr ⟨both.1, Finset.singleton_subset_iff.mpr both.2⟩

/-- Any face containing a cap tip edge lies in the designated cap. -/
theorem subset_cap_of_tipEdge {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {F : Finset (Vertex n)} (hF : F ∈ cappedCycle h3) {i : ZMod n}
    (ht : tipEdge i ⊆ F) : F ⊆ capFacet h3 i :=
  face_subset_cap_of_tips hn hF (ht (Finset.mem_insert_self _ _))
    (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

theorem cap_tip_index_unique {h3 : 3 ∣ n} (hn : 6 ≤ n) {i j : ZMod n}
    (ht : tipEdge i ⊆ capFacet h3 j) : i = j := by
  obtain ⟨a, ha, hal⟩ := cap_offset (ht (Finset.mem_insert_self _ _))
  obtain ⟨b, hb, hbr⟩ := cap_offset
    (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have he := (offsets_of_tips hn ha hb hal hbr).2.2
  rwa [sub_add_cancel] at he

end D5.S3.Topology.StableCategory.CappedCycleGeometry

noncomputable section

namespace D5.S3.Topology.StableCategory.StableRigidLower

open BarycentricGraphDistance (Face Vertex)
open BarycentricBaseRigidity
  (Contiguous faceImage ambientAtDepth baseAtDepth_le baseVertexAtDepth includeVertex retainedVertex
    subdividedVertex sd MaximalFaceCriterion contiguity_chain_fixes_original_vertices)
open ConnectedCategoryGraft (HasCategoricalCover)
open OrdinaryContiguityLift (comp_chains include_subcomplex_simplicial Simplicial)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open PartialOrder (NonemptyFiniteChains)
open Relation (EqvGen ReflTransGen)

open private chainsCongr subdivisionFace
  from D5.S3.Topology.StableCategory.OrdinarySubdivisionTransfer
open private singletonFace from D5.S3.Topology.BarycentricGraphDistance
open private mem_faceImage_iff from D5.S3.Topology.GraphSubdivisionIntervals
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

set_option backward.isDefEq.respectTransparency false

variable {V : Type} {K L : PreAbstractSimplicialComplex V}

-- The face-fence argument is the general one used in ProductStableLower.
section FaceFences

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} {K : PreAbstractSimplicialComplex V}

private def chooseVertex (s : Face K) : Vertex K := by
  let h := (K.isRelLowerSet_faces s.property).1
  exact ⟨h.choose, (K.isRelLowerSet_faces s.property).2
    (Finset.singleton_subset_iff.mpr h.choose_spec) (Finset.singleton_nonempty _)⟩

private theorem chooseVertex_mem (s : Face K) : (chooseVertex s).val ∈ s.val :=
  (K.isRelLowerSet_faces s.property).1.choose_spec

private def chooseOnSingletons (f : Face K →o Face K) (v : Vertex K) : Vertex K :=
  chooseVertex (f (singletonFace v))

private theorem contiguous_of_faceMap_le {f g : Face K →o Face K} (hfg : f ≤ g) :
    Contiguous (chooseOnSingletons f) (chooseOnSingletons g) := by
  intro s hs
  let t : Face K := ⟨s, hs⟩
  have image_subset (h : Face K →o Face K) (hh : h ≤ g) :
      faceImage (chooseOnSingletons h) hs ⊆ (g t).val := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := (mem_faceImage_iff (chooseOnSingletons h) hs y).mp hy
    have hvt : singletonFace v ≤ t := Finset.singleton_subset_iff.mpr hv
    exact (g.monotone hvt) ((OrderHom.le_def.mp hh (singletonFace v)) (chooseVertex_mem _))
  exact (K.isRelLowerSet_faces (g t).property).2
    (Finset.union_subset (image_subset f hfg) (image_subset g le_rfl))
    (((K.isRelLowerSet_faces hs).1.attach.image _).mono Finset.subset_union_left)

/-- A contraction fence on nonempty faces induces a contiguity chain at the
depth of the complex whose faces occur in the fence. -/
private theorem id_contiguity_of_face_poset_contraction (c : Face K)
    (h : EqvGen (· ≤ ·) (OrderHom.id : Face K →o Face K) (OrderHom.const _ c)) :
    ∃ b : Vertex K, ReflTransGen Contiguous (id : Vertex K → Vertex K) (fun _ => b) := by
  have reverse {f g : Vertex K → Vertex K} (hfg : ReflTransGen Contiguous f g) :
      ReflTransGen Contiguous g f := by
    induction hfg with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact (ReflTransGen.single (fun s hs => by
        rw [Finset.union_comm]
        exact hstep s hs)).trans ih
  have lift {f g : Face K →o Face K} (hfg : EqvGen (· ≤ ·) f g) :
      ReflTransGen Contiguous (chooseOnSingletons f) (chooseOnSingletons g) := by
    induction hfg with
    | rel _ _ hle => exact .single (contiguous_of_faceMap_le hle)
    | refl => exact .refl
    | symm _ _ _ ih => exact reverse ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hstart : chooseOnSingletons (OrderHom.id : Face K →o Face K) = id := by
    funext v
    exact Subtype.ext (Finset.mem_singleton.mp (chooseVertex_mem (singletonFace v)))
  have hfinish : chooseOnSingletons (OrderHom.const (Face K) c) = fun _ => chooseVertex c :=
    rfl
  exact ⟨chooseVertex c, by simpa only [hstart, hfinish] using lift h⟩

end FaceFences

private theorem retained_vertex_injective {V : Type} {K : PreAbstractSimplicialComplex V}
    (n : ℕ) : Function.Injective (retainedVertex (J := K) n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro a b h
    apply ih
    apply Subtype.ext
    apply Finset.singleton_injective
    exact congrArg (fun v : Vertex (BarycentricNeighborhoodIteration.iteratedAmbient K (n + 1)).2 => v.val.val) h

section OrderFences

variable {X Y : Type} [PartialOrder X] [PartialOrder Y]

private def Contracts (X : Type) [PartialOrder X] : Prop :=
  ∃ c : X, EqvGen (· ≤ ·) (OrderHom.id : X →o X) (OrderHom.const X c)

private theorem contracts_of_small_cover (p : X) {k : ℕ} (hk : k < 2)
    (h : HasCategoricalCover X k) : Contracts X := by
  obtain ⟨U, hU, cover⟩ := h
  obtain ⟨i, _⟩ := cover p
  have all (x : X) : x ∈ U i := by
    obtain ⟨j, hj⟩ := cover x
    have hji : j = i := by
      apply Fin.ext
      have hk' : k ≤ 1 := Nat.le_of_lt_succ hk
      have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (i.isLt.trans_le hk'))
      have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (j.isLt.trans_le hk'))
      exact hj.trans hi.symm
    exact hji ▸ hj
  obtain ⟨c, hc⟩ := (hU i).2
  let pre : X →o U i := ⟨fun x => ⟨x, all x⟩, fun _ _ hxy => hxy⟩
  let lift (f : U i →o X) : X →o X := f.comp pre
  have hf := map_fence lift
    (fun _ _ hfg => .rel _ _ (fun x => OrderHom.le_def.mp hfg (pre x))) hc
  have start : lift (OrderEmbedding.subtype (U i)).toOrderHom = OrderHom.id := rfl
  have finish : lift (OrderHom.const (U i) c) = OrderHom.const X c := rfl
  exact ⟨c, by simpa only [start, finish] using hf⟩

private theorem contracts_retract (embed : X →o Y) (project : Y →o X)
    (hleft : Function.LeftInverse project embed) (h : Contracts Y) : Contracts X := by
  obtain ⟨c, hc⟩ := h
  let lift (f : Y →o Y) : X →o X := project.comp (f.comp embed)
  have hf := map_fence lift (fun _ _ hfg => .rel _ _
    (fun x => project.monotone (OrderHom.le_def.mp hfg (embed x)))) hc
  have start : lift OrderHom.id = OrderHom.id := by
    apply OrderHom.ext
    exact funext hleft
  have finish : lift (OrderHom.const Y c) = OrderHom.const X (project c) := rfl
  exact ⟨project c, by simpa only [start, finish] using hf⟩

end OrderFences

private def depthFaces (r : ℕ) :
    letI : PartialOrder (finiteSpaceSubdivision (Face K) r).1 :=
      (finiteSpaceSubdivision (Face K) r).2
    Face (ambientAtDepth K r).2 ≃o (finiteSpaceSubdivision (Face K) r).1 := by
  cases r with
  | zero => exact OrderIso.refl _
  | succ r =>
    induction r with
    | zero => exact subdivisionFace K
    | succ r ih =>
      letI : PartialOrder (finiteSpaceSubdivision (Face K) (r + 1)).1 :=
        (finiteSpaceSubdivision (Face K) (r + 1)).2
      change Face (sd (ambientAtDepth K (r + 1)).2) ≃o
        NonemptyFiniteChains (finiteSpaceSubdivision (Face K) (r + 1)).1
      exact OrderIso.trans (subdivisionFace (ambientAtDepth K (r + 1)).2) (chainsCongr ih)

/-- The presence of two distinct original vertices in a rigid subcomplex
forces at least two pieces in every same-depth categorical lower cover. -/
theorem cover_lower_of_rigid_subcomplex (hLK : L ≤ K) (rigid : MaximalFaceCriterion K L)
    {a b : Vertex L} (hne : a ≠ b) (r k : ℕ)
    (cover : @HasCategoricalCover (finiteSpaceSubdivision (Face K) r).1
      (finiteSpaceSubdivision (Face K) r).2 k) : 2 ≤ k := by
  let : PartialOrder (finiteSpaceSubdivision (Face K) r).1 :=
    (finiteSpaceSubdivision (Face K) r).2
  let e := depthFaces (K := K) r
  let inc := includeVertex (baseAtDepth_le hLK r)
  let aR := baseVertexAtDepth hLK r a
  let bR := baseVertexAtDepth hLK r b
  by_contra hk
  obtain ⟨p, hp⟩ := contracts_retract
    (⟨e, e.monotone⟩ : Face (ambientAtDepth K r).2 →o (finiteSpaceSubdivision (Face K) r).1)
    ⟨e.symm, e.symm.monotone⟩ e.symm_apply_apply
    (contracts_of_small_cover (e (singletonFace (inc aR))) (Nat.lt_of_not_ge hk) cover)
  obtain ⟨c, hc⟩ := id_contiguity_of_face_poset_contraction p hp
  have incSimplicial : Simplicial inc := include_subcomplex_simplicial (baseAtDepth_le hLK r)
  have idSimplicial : Simplicial (id : Vertex (ambientAtDepth K r).2 → _) :=
    include_subcomplex_simplicial (le_refl _)
  have path : ReflTransGen Contiguous inc (fun _ => c) :=
    comp_chains inc id incSimplicial idSimplicial hc
  have ha := contiguity_chain_fixes_original_vertices hLK rigid r path a
  have hb := contiguity_chain_fixes_original_vertices hLK rigid r path b
  have he : inc aR = inc bR := ha.symm.trans hb
  cases r with
  | zero =>
    exact hne (Subtype.ext (congrArg (fun v : Vertex K => v.val) he))
  | succ r =>
    have h := retained_vertex_injective r he
    apply hne
    apply Subtype.ext
    apply Finset.singleton_injective
    exact congrArg (fun v : Vertex (sd K) => v.val.val) h

end D5.S3.Topology.StableCategory.StableRigidLower

end

namespace D5.S3.Topology.StableCategory.ExactCappedCycleExtension

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open FacetClusterFold (facesIn)
open MixedSimplexChart (simplex)
open Relation (EqvGen)
open CappedCycleSupport
open CappedCycleGeometry
open CappedCycleRigidity (card_cap bridge_of_tetrahedron)
open CappedConeAttachment (extends_categorical_partition)

variable {V : Type} [DecidableEq V] {n : ℕ}

private theorem mem_mapped {W : Type} {K : PreAbstractSimplicialComplex W}
    {f : W ↪ V} {s : Finset V} :
    s ∈ K.map f ↔ ∃ t ∈ K, t.map f = s := by
  change (∃ t ∈ K, t.image f = s) ↔ _
  classical
  simp only [Finset.map_eq_image]

private theorem map_face {W : Type} {K : PreAbstractSimplicialComplex W}
    (f : W ↪ V) {s : Finset W} (hs : s ∈ K) : s.map f ∈ K.map f :=
  mem_mapped.mpr ⟨s, hs, rfl⟩

private theorem map_mono {W : Type} {K L : PreAbstractSimplicialComplex W}
    (f : W ↪ V) (h : K ≤ L) : K.map f ≤ L.map f := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_mapped.mp ht
  exact map_face f (h hs)

omit [DecidableEq V] in
private theorem singleton_preimage {W : Type} {f : W ↪ V}
    {s : Finset W} {x : V} (h : s.map f = {x}) :
    ∃ a, s = {a} ∧ f a = x := by
  have hc : s.card = 1 := by
    simpa only [Finset.card_map, Finset.card_singleton] using congrArg Finset.card h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  exact ⟨a, ha, Finset.singleton_inj.mp (by simpa only [ha, Finset.map_singleton] using h)⟩

omit [DecidableEq V] in
private theorem simplex_le_of_face {K : PreAbstractSimplicialComplex V} {s : Finset V}
    (hs : s ∈ K) : simplex s ≤ K :=
  fun _ ht => (K.isRelLowerSet_faces hs).2 ht.2 ht.1

omit [DecidableEq V] in
private theorem singleton_of_mem {K : PreAbstractSimplicialComplex V}
    {s : Finset V} (hs : s ∈ K) {x : V} (hx : x ∈ s) : ({x} : Finset V) ∈ K :=
  (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty _)

private theorem core_cone_mapped (e : Vertex n ↪ V)
    {b : Vertex n} (hb : b ∈ centres n) :
    ∀ F ∈ (cycleCore n).map e, insert (e b) F ∈ (cycleCore n).map e := by
  intro F hF
  obtain ⟨s, hs, rfl⟩ := mem_mapped.mp hF
  rw [← Finset.map_insert]
  exact map_face e (insert_centre_mem_core hb hs)

private theorem singleton_core_mapped {h3 : 3 ∣ n} (e : Vertex n ↪ V)
    (x : V) (hx : ({x} : Finset V) ∈ (cappedCycle h3).map e) :
    ({x} : Finset V) ∈ (cycleCore n).map e := by
  obtain ⟨s, _, he⟩ := mem_mapped.mp hx
  obtain ⟨a, rfl, rfl⟩ := singleton_preimage he
  simpa only [Finset.map_singleton] using map_face e (singleton_mem_core a)

/-- The two categorical regions survive any embedding of the incoming
capped cycle whose only old vertices belong to the entering tetrahedron. -/
theorem extend_over_capped_cycle
    {h3 : 3 ∣ n} (hn : 6 ≤ n) (e : Vertex n ↪ V)
    {A R : PreAbstractSimplicialComplex V}
    (I : Finset (Vertex n)) (hI : I ∈ cappedCycle h3) (hCard : I.card = 4)
    (hOld : I.map e ∈ R) (hRA : R ≤ A) (hBA : (cappedCycle h3).map e ≤ A)
    (fresh : ∀ x : Vertex n, ({e x} : Finset V) ∈ R → x ∈ I)
    (connected : ∀ s t : Face A, EqvGen (· ≤ ·) s t)
    (oldBlue : Set (Face A)) (oldLower : IsLowerSet oldBlue)
    (oldIn : oldBlue ⊆ facesIn A R) (oldCat : Categorical oldBlue)
    (oldRed : Categorical (facesIn A R \ oldBlue))
    (singleBlue : ∀ s : Face A, s.val ∈ R → s.val.card = 1 → s ∈ oldBlue) :
    ∃ Blue : Set (Face A),
      IsLowerSet Blue ∧ Blue ⊆ facesIn A (R ⊔ (cappedCycle h3).map e) ∧
      Categorical Blue ∧ Categorical (facesIn A (R ⊔ (cappedCycle h3).map e) \ Blue) ∧
      (∀ s : Face A, s.val ∈ R ⊔ (cappedCycle h3).map e →
        s.val.card = 1 → s ∈ Blue) := by
  classical
  let : NeZero n := ⟨by omega⟩
  let B := (cappedCycle h3).map e
  let Core := (cycleCore n).map e
  obtain ⟨v, b, hv, hb, hbC, hQ⟩ := bridge_of_tetrahedron hn hI hCard
  let Q := insert v I
  have Qcard : Q.card = 5 := by simp only [Q, Finset.card_insert_of_notMem hv, hCard]
  have marked_ne_Q {i : ZMod n} (hi : capFacet h3 i ≠ Q)
      (hc : tipEdge i ⊆ Q) : False := by
    have hsub := subset_cap_of_tipEdge hn hQ hc
    exact hi (Finset.eq_of_subset_of_card_le hsub (by rw [card_cap hn i, Qcard])).symm
  let caps := {i : ZMod n // capFacet h3 i ≠ Q}
  let mark (i : caps) : Face A := ⟨(tipEdge i.val).map e,
    hBA (map_face e (tipEdge_mem h3 i.val))⟩
  let cap (i : caps) : Face A := ⟨(capFacet h3 i.val).map e,
    hBA (map_face e (capFacet_mem h3 i.val))⟩
  have marksPrivate (i : caps) : (mark i).val ∉ R := by
    intro hi
    apply marked_ne_Q i.property
    intro x hx
    exact Finset.mem_insert_of_mem (fresh x (singleton_of_mem hi (Finset.mem_map.mpr ⟨x,hx,rfl⟩)))
  have marksBelow (i : caps) : mark i ≤ cap i :=
    Finset.map_subset_map.mpr (tipEdge_subset_cap h3 i.val)
  have markBound (i : caps) {s : Face A} (hs : s.val ∈ B) (hm : mark i ≤ s) :
      s ≤ cap i := by
    obtain ⟨t, ht, he⟩ := mem_mapped.mp hs
    change (tipEdge i.val).map e ⊆ s.val at hm
    change s.val ⊆ (capFacet h3 i.val).map e
    rw [← he] at hm ⊢
    exact Finset.map_subset_map.mpr (subset_cap_of_tipEdge hn ht
      (Finset.map_subset_map.mp hm))
  have distinct (i j : caps) (h : mark i ≤ cap j) : i = j := by
    apply Subtype.ext
    exact cap_tip_index_unique hn (Finset.map_subset_map.mp h)
  have allCaps (s : Face A) (hs : s.val ∈ B)
      (hsBody : s.val ∉ Core ⊔ simplex (insert (e v) (I.map e))) : ∃ i, mark i ≤ s := by
    obtain ⟨t, ht, he⟩ := mem_mapped.mp hs
    have htCore : t ∉ cycleCore n := fun h => hsBody (Or.inl (he ▸ map_face e h))
    obtain ⟨i, hi, htCap⟩ := outside_core_has_tipEdge ht htCore
    have hiQ : capFacet h3 i ≠ Q := by
      intro heq
      apply hsBody
      right
      rw [← Finset.map_insert]
      refine ⟨(A.isRelLowerSet_faces s.property).1, ?_⟩
      rw [← he]
      apply Finset.map_subset_map.mpr
      change t ⊆ Q
      rwa [← heq]
    refine ⟨⟨i, hiQ⟩, ?_⟩
    change (tipEdge i).map e ⊆ s.val
    rw [← he]
    exact Finset.map_subset_map.mpr hi
  refine extends_categorical_partition (I := caps) (Core := Core) (I.map e) (e v) (e b)
    hOld (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (fun h => hv (fresh v h)) hRA hBA
    ?_ (map_mono e cycleCore_le_capped) (core_cone_mapped e hbC) ?_
    (singleton_core_mapped e) mark cap marksPrivate marksBelow
    (fun i => map_face e (capFacet_mem h3 i.val)) markBound distinct allCaps
    (fun i => connected (cap i)) oldBlue oldLower oldIn oldCat oldRed singleBlue
  · rw [← Finset.map_insert]
    exact simplex_le_of_face (map_face e hQ)
  · intro x hx hBx
    obtain ⟨t, _, he⟩ := mem_mapped.mp hBx
    obtain ⟨a, _, rfl⟩ := singleton_preimage he
    exact Finset.mem_map.mpr ⟨a, fresh a hx, rfl⟩

end D5.S3.Topology.StableCategory.ExactCappedCycleExtension


namespace D5.S3.Topology.StableCategory.ExactCappedCycleExtension

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open FacetClusterFold (facesIn)
open MixedSimplexChart (simplex)
open Relation (EqvGen)
open CappedCycleSupport
open CappedCycleGeometry
open CappedCycleRigidity (bridge_of_tetrahedron)
open SubdivisionCategoricalCover (hasCategoricalCover_double_subdivision)
open PartialOrder (NonemptyFiniteChains)
open ConnectedCategoryGraft (HasCategoricalCover)

variable {V : Type} [DecidableEq V]


private theorem linked_of_singleton_cone {V : Type} [DecidableEq V]
    {A B : PreAbstractSimplicialComplex V} (hBA : B ≤ A) (b : V)
    (hbS : ({b} : Finset V) ∈ A)
    (edges : ∀ x : V, ({x} : Finset V) ∈ B → ({b, x} : Finset V) ∈ A)
    (s : Face A) (hs : s.val ∈ B) :
    EqvGen (· ≤ ·) s (⟨{b}, hbS⟩ : Face A) := by
  obtain ⟨x, hx⟩ := (B.isRelLowerSet_faces hs).1
  have hX : ({x} : Finset V) ∈ B := (B.isRelLowerSet_faces hs).2
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty _)
  let point : Face A := ⟨{x}, hBA hX⟩
  let edge : Face A := ⟨{b, x}, edges x hX⟩
  have pt_le_s : point ≤ s := Finset.singleton_subset_iff.mpr hx
  have pt_le_edge : point ≤ edge := Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have b_le_edge : (⟨{b}, hbS⟩ : Face A) ≤ edge :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  exact .trans _ _ _ (.symm _ _ (.rel _ _ pt_le_s))
    (.trans _ _ _ (.rel _ _ pt_le_edge) (.symm _ _ (.rel _ _ b_le_edge)))

/-- A finite succession of capped-cycle blocks, each sharing a single
tetrahedron with the retained complex. The initial tetrahedron can be
chosen inside the first block. -/
inductive CappedCycleGluing : PreAbstractSimplicialComplex V → Prop
  | start (S : Finset V) (hS : S.card = 4) : CappedCycleGluing (simplex S)
  | attach {R : PreAbstractSimplicialComplex V} (old : CappedCycleGluing R)
      (n : ℕ) (h3 : 3 ∣ n) (hn : 6 ≤ n) (e : Vertex n ↪ V)
      (I : Finset (Vertex n)) (hI : I ∈ cappedCycle h3) (cardI : I.card = 4)
      (gate : I.map e ∈ R) (fresh : ∀ x : Vertex n, ({e x} : Finset V) ∈ R → x ∈ I) :
      CappedCycleGluing (R ⊔ (cappedCycle h3).map e)

private theorem linked_of_gluing {K : PreAbstractSimplicialComplex V}
    (built : CappedCycleGluing K) :
    ∀ {A : PreAbstractSimplicialComplex V}, K ≤ A →
      ∀ s t : Face A, s.val ∈ K → t.val ∈ K → EqvGen (· ≤ ·) s t := by
  induction built with
  | start S hS =>
    intro A hA s t hs ht
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let p : Face A := ⟨S, hA ⟨hne, Finset.Subset.refl _⟩⟩
    exact .trans _ p _ (.rel _ _ hs.2) (.symm _ _ (.rel _ _ ht.2))
  | @attach R hr n h3 hn e I hI cardI gate fresh ih =>
    intro A hA s t hs ht
    let B := (cappedCycle h3).map e
    have hRA : R ≤ A := le_sup_left.trans hA
    have hBA : B ≤ A := le_sup_right.trans hA
    obtain ⟨_, b, _, hb, hbC, _⟩ := bridge_of_tetrahedron hn hI cardI
    have hbR : ({e b} : Finset V) ∈ R := singleton_of_mem gate
      (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
    let p : Face A := ⟨{e b}, hRA hbR⟩
    have edge (x : V) (hx : ({x} : Finset V) ∈ B) : ({e b, x} : Finset V) ∈ A :=
      hBA (map_mono e cycleCore_le_capped (core_cone_mapped e hbC _
        (singleton_core_mapped e x hx)))
    have path (z : Face A) (hz : z.val ∈ R ⊔ B) : EqvGen (· ≤ ·) z p :=
      hz.elim (fun h => ih hRA z p h hbR)
        (linked_of_singleton_cone hBA (e b) p.property edge z)
    exact .trans _ p _ (path s hs) (.symm _ _ (path t ht))

private theorem partition_of_gluing {K A : PreAbstractSimplicialComplex V}
    (built : CappedCycleGluing K) (hKA : K ≤ A)
    (connected : ∀ s t : Face A, EqvGen (· ≤ ·) s t) :
    ∃ Blue : Set (Face A), IsLowerSet Blue ∧ Blue ⊆ facesIn A K ∧
      Categorical Blue ∧ Categorical (facesIn A K \ Blue) ∧
      (∀ s : Face A, s.val ∈ K → s.val.card = 1 → s ∈ Blue) := by
  induction built with
  | start S hS =>
    let Blue := facesIn A (simplex S)
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let p : Face A := ⟨S, hKA ⟨hne, Finset.Subset.refl _⟩⟩
    refine ⟨Blue, ?_, (fun _ h => h), ⟨p, .rel _ _ (fun s => s.property.2)⟩,
      ⟨p, .rel _ _ (fun s => (s.property.2 s.property.1).elim)⟩, fun _ hs _ => hs⟩
    intro a b hba ha
    exact ((simplex S).isRelLowerSet_faces ha).2 hba (A.isRelLowerSet_faces b.property).1
  | @attach R hr n h3 hn e I hI cardI gate fresh ih =>
    have hRA : R ≤ A := le_sup_left.trans hKA
    have hBA : (cappedCycle h3).map e ≤ A := le_sup_right.trans hKA
    obtain ⟨Blue, lower, hIn, blueCat, redCat, single⟩ := ih hRA
    exact extend_over_capped_cycle hn e I hI cardI gate hRA hBA fresh connected
      Blue lower hIn blueCat redCat single

/-- Arbitrary simplex gluings of capped cycles admit a categorical lower
two-cover after two ordinary subdivisions. -/
theorem two_cover_of_capped_cycle_gluing [Finite V]
    {K : PreAbstractSimplicialComplex V} (built : CappedCycleGluing K) :
    HasCategoricalCover (NonemptyFiniteChains (NonemptyFiniteChains (Face K))) 2 := by
  classical
  let : Finite (Face K) := Finite.of_injective Subtype.val Subtype.val_injective
  have connected (s t : Face K) : EqvGen (· ≤ ·) s t :=
    linked_of_gluing built le_rfl s t s.property t.property
  obtain ⟨Blue, _, _, catBlue, catRed, _⟩ := partition_of_gluing built le_rfl connected
  apply hasCategoricalCover_double_subdivision catBlue catRed
  intro s
  by_cases hs : s ∈ Blue
  · exact Or.inl hs
  · exact Or.inr ⟨s.property, hs⟩

end D5.S3.Topology.StableCategory.ExactCappedCycleExtension

namespace D5.S3.Topology.StableCategory.ExactCappedCycleExtension

open BarycentricGraphDistance (Face)
open BarycentricBaseRigidity (MaximalFaceCriterion)
open CappedCycleSupport
open CappedCycleGeometry
open CappedCycleRigidity (exists_separating_facet card_core card_cap)
open ConnectedCategoryGraft (HasCategoricalCover)
open OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open StableRigidLower (cover_lower_of_rigid_subcomplex)

variable {V : Type} [DecidableEq V]

private theorem mapped_cappedCycle_rigid {n : ℕ} {h3 : 3 ∣ n}
    {K : PreAbstractSimplicialComplex V} (hn : 6 ≤ n)
    (e : Vertex n ↪ V)
    (hsub : (cappedCycle h3).map e ≤ K)
    (hcard : ∀ F ∈ K, F.card ≤ 5) :
    MaximalFaceCriterion K ((cappedCycle h3).map e) := by
  intro a w grow
  by_contra hw
  obtain ⟨f, _, hf⟩ := mem_mapped.mp a.property
  obtain ⟨u, _, hu⟩ := singleton_preimage hf
  have witnesses : ∃ G ∈ cappedCycle h3, G.card = 5 ∧ u ∈ G ∧ w ∉ G.map e := by
    by_cases he : ∃ v, e v = w
    · obtain ⟨v, rfl⟩ := he
      have huv : u ≠ v := fun h => hw (h ▸ hu)
      obtain ⟨G, hG, hc, hGu, hvG⟩ := exists_separating_facet (h3 := h3) hn huv
      refine ⟨G, hG, hc, hGu, ?_⟩
      intro h
      obtain ⟨t, ht, he⟩ := Finset.mem_map.mp h
      exact hvG (e.injective he ▸ ht)
    · let : NeZero n := ⟨by omega⟩
      obtain ⟨v, hv⟩ := exists_ne u
      obtain ⟨G, hG, hc, hGu, _⟩ := exists_separating_facet (h3 := h3) hn hv.symm
      exact ⟨G, hG, hc, hGu, fun h => he (Finset.mem_map.mp h |>.imp
        (fun x hx => hx.2))⟩
  obtain ⟨G, hG, hcardG, huG, hwG⟩ := witnesses
  let F : Face ((cappedCycle h3).map e) := ⟨G.map e, map_face e hG⟩
  have hfive : F.val.card = 5 := by simpa only [F, Finset.card_map] using hcardG
  have hmax : IsMax F := by
    intro g hfg
    exact (Finset.eq_of_subset_of_card_le hfg (hfive ▸ hcard g.val (hsub g.property))).ge
  have ha : a.val ∈ F.val := Finset.mem_map.mpr ⟨u, huG, hu⟩
  have hGrow : insert w F.val ∈ K := by
    convert grow F hmax ha using 3
  have hbig := hcard (insert w F.val) hGrow
  rw [Finset.card_insert_of_notMem hwG, hfive] at hbig
  omega

private theorem gluing_rank {K : PreAbstractSimplicialComplex V} (built : CappedCycleGluing K) :
    ∀ F ∈ K, F.card ≤ 5 := by
  induction built with
  | start S hS =>
    intro F hF
    exact (Finset.card_le_card hF.2).trans (by rw [hS]; decide)
  | @attach R hr n h3 hn e I hI cardI gate fresh ih =>
    intro F hF
    rcases hF with hF | hF
    · exact ih F hF
    · let : NeZero n := ⟨by omega⟩
      obtain ⟨G, ⟨_, i, hcore | hcap⟩, rfl⟩ := mem_mapped.mp hF
      · exact (Finset.card_map e (s := G)).trans_le
          ((Finset.card_le_card hcore).trans (by rw [card_core hn i]))
      · exact (Finset.card_map e (s := G)).trans_le
          ((Finset.card_le_card hcap).trans (by rw [card_cap hn i]))

/-- Once at least one capped block has been attached, two is the least
categorical-cover size attained among the ordinary subdivisions. -/
theorem stable_category_two_of_capped_cycle_gluing [Finite V]
    {K : PreAbstractSimplicialComplex V} (built : CappedCycleGluing K)
    {n : ℕ} {h3 : 3 ∣ n} (hn : 6 ≤ n) (e : Vertex n ↪ V)
    (block : (cappedCycle h3).map e ≤ K) :
    IsLeast {k : ℕ | ∃ r : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) r).1
      (finiteSpaceSubdivision (Face K) r).2 k} 2 := by
  refine ⟨⟨2, two_cover_of_capped_cycle_gluing built⟩, ?_⟩
  rintro k ⟨r, cover⟩
  let a₀ : Vertex n := Sum.inl 0
  let a₁ : Vertex n := Sum.inl 1
  let A := (cappedCycle h3).map e
  let a : BarycentricGraphDistance.Vertex A := ⟨e a₀, by
    simpa only [Finset.map_singleton] using
      map_face e (cycleCore_le_capped (singleton_mem_core a₀))⟩
  let b : BarycentricGraphDistance.Vertex A := ⟨e a₁, by
    simpa only [Finset.map_singleton] using
      map_face e (cycleCore_le_capped (singleton_mem_core a₁))⟩
  have hne : a ≠ b := by
    intro h
    have he : e a₀ = e a₁ := congrArg Subtype.val h
    exact (by decide : (0 : ZMod 3) ≠ 1) (Sum.inl.inj (e.injective he))
  exact cover_lower_of_rigid_subcomplex block
    (mapped_cappedCycle_rigid hn e block (gluing_rank built)) hne r k cover

end D5.S3.Topology.StableCategory.ExactCappedCycleExtension
