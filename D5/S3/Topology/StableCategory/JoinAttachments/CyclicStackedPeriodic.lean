/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedPeriodic
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedPeriodic
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: The old complement of the cyclic stacked complex has a period-four fence. -/

import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedLower
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeSubcomplexGluing
import D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization

/-! The complement fence uses supports of span at most four. Each old
facet gives an injective chart on these supports. Reduction modulo four
commutes with the chart because the cycle length is divisible by four. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedPeriodic

open CyclicStackedWindows
open RelativeConeSubcomplexGluing (OldComplement complementInclusion
  two_cover_of_subcomplex_complement)
open BarycentricGraphDistance (Face)
open Relation (EqvGen ReflTransGen)

variable {n : ℕ} [NeZero n]

private abbrev J (n : ℕ) [NeZero n] := cyclicStacked 4 n

private def label (i : Fin n) (a : ℕ) : Fin (n + 1) := (advance i a).castSucc

private theorem advance_zero (i : Fin n) : advance i 0 = i := by simp [advance]

private theorem advance_add (i : Fin n) (a b : ℕ) :
    advance i (a + b) = advance (advance i a) b := by
  have h : Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
    rw [Fin.add_ofNat]
    apply Fin.ext
    simp only [Fin.val_ofNat, Nat.mod_add_mod]
  simp only [advance, h, add_assoc]

private theorem label_add (i : Fin n) (a b : ℕ) :
    label i (a + b) = label (advance i a) b := by rw [label, advance_add]; rfl

private theorem label_zero (i : Fin n) : label i 0 = i.castSucc := by
  simp [label, advance_zero]

private theorem label_eq {i : Fin n} {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : label i a = label i b) : a = b := by
  have he := congrArg (rank i) (Fin.castSuccEmb.injective h)
  simpa only [rank_advance i ha, rank_advance i hb] using he

private theorem phase_advance (hper : 4 ∣ n) (i : Fin n) (a : ℕ) :
    (advance i a).val % 4 = (i.val % 4 + a) % 4 := by
  rw [advance, Fin.add_ofNat, Fin.val_ofNat, Nat.mod_mod_of_dvd _ hper, Nat.mod_add_mod]

private def generated {V I : Type} (facets : I → Finset V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ facets i}
  isRelLowerSet_faces := by
    rintro s ⟨hne, i, hs⟩
    exact ⟨hne, fun t ht htn => ⟨htn, i, ht.trans hs⟩⟩

private def edgeOffsets (a k : ℕ) : Finset ℕ := {a, a + k}

private def edge (i : Fin n) (k : ℕ) : Finset (Fin (n + 1)) :=
  (edgeOffsets 0 k).image (label i)

private theorem map_edgeOffsets (i : Fin n) (a k : ℕ) :
    (edgeOffsets a k).image (label i) = edge (advance i a) k := by
  simp [edgeOffsets, edge, label_add, label_zero]
  rfl

/-- The old graph with clockwise steps one and two. -/
def shortGraph (n : ℕ) [NeZero n] : PreAbstractSimplicialComplex (Fin (n + 1)) :=
  generated (fun t : Fin n × Fin 2 => edge t.1 (t.2.val + 1))

/-- The cycle of even old vertices with clockwise step two. -/
def evenCycle (n : ℕ) [NeZero n] : PreAbstractSimplicialComplex (Fin (n + 1)) :=
  generated (fun i : {i : Fin n // i.val % 2 = 0} => edge i.val 2)

private def supportSpan (k : Fin 3) : ℕ :=
  if k = 0 then 3 else if k = 1 then 4 else 2

private theorem supportSpan_bounds (k : Fin 3) : 2 ≤ supportSpan k ∧ supportSpan k ≤ 4 := by
  decide +revert

private def supportOffsets (a : ℕ) (k : Fin 3) : Finset ℕ :=
  if k = 2 then {a, a + 1, a + 2} else edgeOffsets a (supportSpan k)

private def support (i : Fin n) (k : Fin 3) : Finset (Fin (n + 1)) :=
  (supportOffsets 0 k).image (label i)

private theorem map_supportOffsets (i : Fin n) (a : ℕ) (k : Fin 3) :
    (supportOffsets a k).image (label i) = support (advance i a) k := by
  by_cases h : k = 2 <;>
    simp [support, supportOffsets, h, edgeOffsets, label_zero, label_add] <;> rfl

private theorem left_mem_supportOffsets (a : ℕ) (k : Fin 3) :
    a ∈ supportOffsets a k := by
  by_cases h : k = 2 <;> simp [supportOffsets, h, edgeOffsets]

private theorem mem_supportOffsets_bounds {a q : ℕ} {k : Fin 3}
    (hq : q ∈ supportOffsets a k) : a ≤ q ∧ q ≤ a + supportSpan k := by
  by_cases h : k = 2
  · subst k
    simp [supportOffsets, supportSpan] at hq ⊢
    omega
  · simp only [supportOffsets, ite_eq_right h, edgeOffsets, Finset.mem_insert,
      Finset.mem_singleton] at hq
    omega

private def baseWindow : Finset ℕ := {0, 1, 2, 3, 4}

private theorem mem_baseWindow {a : ℕ} : a ∈ baseWindow ↔ a ≤ 4 := by
  simp only [baseWindow, Finset.mem_insert, Finset.mem_singleton]
  omega

private def baseFacet (d : Fin 3) : Finset ℕ := baseWindow.erase (d.val + 1)

private def facetOffsets (a : ℕ) (d : Fin 3) : Finset ℕ :=
  (baseFacet d).image (a + ·)

private theorem mem_facet_iff (hn : 4 < n) (i : Fin n) (d : Fin 3) {a : ℕ} (ha : a < n) :
    label i a ∈ facet (D := 4) i d ↔ a ∈ baseFacet d := by
  have hd : d.val + 1 < n := by have := d.isLt; omega
  have hne : label i a = label i (d.val + 1) ↔ a = d.val + 1 :=
    ⟨label_eq ha hd, congrArg (label i)⟩
  rw [facet, baseFacet, Finset.mem_erase, Finset.mem_erase]
  change (label i a ≠ label i (d.val + 1) ∧ (advance i a).castSucc ∈ window 4 i) ↔ _
  rw [castSucc_mem_window, rank_advance i ha, mem_baseWindow]
  exact and_congr (not_congr hne) Iff.rfl

private theorem map_baseWindow (i : Fin n) (hn : 4 < n) :
    baseWindow.image (label i) = window 4 i := by
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have hl := mem_baseWindow.mp ha
    exact castSucc_mem_window.mpr (by rw [rank_advance i (hl.trans_lt hn)]; exact hl)
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_window.mp hv
    exact Finset.mem_image.mpr ⟨rank i x, mem_baseWindow.mpr hx, by simp [label]⟩

private theorem map_baseFacet (i : Fin n) (hn : 4 < n) (d : Fin 3) :
    (baseFacet d).image (label i) = facet (D := 4) i d := by
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_facet_iff hn i d
      ((mem_baseWindow.mp (Finset.mem_of_mem_erase ha)).trans_lt hn)).mpr ha
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_window.mp (Finset.mem_of_mem_erase hv)
    have he : label i (rank i x) = x.castSucc := by simp [label]
    exact Finset.mem_image.mpr ⟨rank i x, (mem_facet_iff hn i d (hx.trans_lt hn)).mp
      (he ▸ hv), he⟩

private theorem map_facetOffsets (i : Fin n) (hn : 4 < n) (a : ℕ) (d : Fin 3) :
    (facetOffsets a d).image (label i) = facet (D := 4) (advance i a) d := by
  rw [facetOffsets, Finset.image_image, ← map_baseFacet _ hn]
  simp only [Function.comp_def, label_add]

/-- The window description gives exactly the generating tetrahedra of
the original cyclic stacked base used in the twelve-vertex construction. -/
theorem cyclic_stacked_eq_original (hn : 4 < n) :
    cyclicStacked 4 n = RelativeConeSubcomplexGluing.cyclicStacked n := by
  apply SetLike.coe_injective
  ext s
  change (s.Nonempty ∧ ∃ (i : Fin n) (d : Fin 3), s ⊆ facet (D := 4) i d) ↔
    (s.Nonempty ∧ ∃ t : Fin n × Fin 3, s ⊆
      (({t.1, t.1 + 1, t.1 + 2, t.1 + 3, t.1 + 4} : Finset (Fin n)).erase
        (t.1 + Fin.ofNat n (t.2.val + 1))).image Fin.castSucc)
  constructor
  · rintro ⟨hne, i, d, hsub⟩
    exact ⟨hne, (i, d), facet_four hn i d ▸ hsub⟩
  · rintro ⟨hne, ⟨i, d⟩, hsub⟩
    exact ⟨hne, i, d, (facet_four hn i d).symm ▸ hsub⟩

set_option maxRecDepth 4096 in
private theorem support_classification :
    ∀ s ∈ baseWindow.powerset, s.Nonempty →
      (∃ t : Fin 5 × Fin 2, s ⊆ edgeOffsets t.1.val (t.2.val + 1)) ∨
      ∃ t : Fin 5 × Fin 3, supportOffsets t.1.val t.2 ⊆ s := by
  decide

private theorem some_support (hn : 4 < n) (s : OldComplement (shortGraph n) (J n)) :
    ∃ t : Fin n × Fin 3, support t.1 t.2 ⊆ s.val.val := by
  obtain ⟨hne, i, d, hs⟩ := mem_cyclicStacked.mp s.val.property
  let localFace := baseWindow.filter (fun a => label i a ∈ s.val.val)
  have himage : localFace.image (label i) = s.val.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp ha).2
    · intro hv
      have hw : v ∈ window 4 i := Finset.mem_of_mem_erase (hs hv)
      rw [← map_baseWindow i hn] at hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hv⟩)
  have hlocal : localFace.Nonempty := by
    rw [← himage] at hne
    exact Finset.Nonempty.of_image hne
  rcases support_classification localFace
    (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hlocal with
    ⟨⟨a, k⟩, h⟩ | ⟨⟨a, k⟩, h⟩
  · exfalso
    apply s.property
    refine ⟨hne, (advance i a.val, k), ?_⟩
    change s.val.val ⊆ edge (advance i a.val) (k.val + 1)
    rw [← map_edgeOffsets, ← himage]
    exact Finset.image_subset_image h
  · refine ⟨(advance i a.val, k), ?_⟩
    rw [← map_supportOffsets, ← himage]
    exact Finset.image_subset_image h

private def firstOffset (p a : ℕ) (k : Fin 3) : ℕ :=
  let r := a + supportSpan k
  if k = 2 ∧ (p + r) % 4 = 1 then r - 1 else r

private def lastOffset (p a : ℕ) (k : Fin 3) : ℕ :=
  let r := a + supportSpan k
  let phase := (p + r) % 4
  if phase % 2 = 0 then r else if k = 2 ∨ phase = 3 then r + 1 else r - 1

private theorem firstOffset_add (p a : ℕ) (k : Fin 3) :
    a + firstOffset ((p + a) % 4) 0 k = firstOffset p a k := by
  have := supportSpan_bounds k
  simp only [firstOffset, Nat.zero_add]
  have h : ((p + a) % 4 + supportSpan k) % 4 = (p + (a + supportSpan k)) % 4 := by omega
  rw [h]
  split <;> omega

private theorem lastOffset_add (p a : ℕ) (k : Fin 3) :
    a + lastOffset ((p + a) % 4) 0 k = lastOffset p a k := by
  have := supportSpan_bounds k
  simp only [lastOffset, Nat.zero_add]
  have h : ((p + a) % 4 + supportSpan k) % 4 = (p + (a + supportSpan k)) % 4 := by omega
  rw [h]
  split
  · rfl
  · split <;> omega

private def firstVertex (t : Fin n × Fin 3) : Fin (n + 1) :=
  label t.1 (firstOffset (t.1.val % 4) 0 t.2)

private def lastVertex (t : Fin n × Fin 3) : Fin (n + 1) :=
  label t.1 (lastOffset (t.1.val % 4) 0 t.2)

private theorem firstVertex_transport (hper : 4 ∣ n) (i : Fin n) (a : ℕ) (k : Fin 3) :
    firstVertex (advance i a, k) = label i (firstOffset (i.val % 4) a k) := by
  rw [firstVertex, phase_advance hper, ← label_add, firstOffset_add]

private theorem lastVertex_transport (hper : 4 ∣ n) (i : Fin n) (a : ℕ) (k : Fin 3) :
    lastVertex (advance i a, k) = label i (lastOffset (i.val % 4) a k) := by
  rw [lastVertex, phase_advance hper, ← label_add, lastOffset_add]

private theorem first_mem_localSupport (p : Fin 4) (k : Fin 3) :
    firstOffset p.val 0 k ∈ supportOffsets 0 k := by decide +revert

private theorem first_mem_support (t : Fin n × Fin 3) : firstVertex t ∈ support t.1 t.2 :=
  Finset.mem_image_of_mem _ (first_mem_localSupport ⟨t.1.val % 4, Nat.mod_lt _ (by decide)⟩ t.2)

-- Twelve cases for the starting phase and deleted offset. The target
-- facet starts at offset zero or one, and the target edge starts even.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks candidate witnesses across the finite offset table.
private theorem facet_phase (p : Fin 4) (d : Fin 3) :
    ∃ (shift : Fin 2) (deleted : Fin 3) (start : Fin 5),
      (p.val + start.val) % 2 = 0 ∧
      ∀ (a : Fin 5) (k : Fin 3), supportOffsets a.val k ⊆ baseFacet d →
        firstOffset p.val a.val k ∈ facetOffsets shift.val deleted ∧
        lastOffset p.val a.val k ∈ facetOffsets shift.val deleted ∧
        lastOffset p.val a.val k ∈ edgeOffsets start.val 2 := by
  decide +revert

-- Unwrap a whole support inside its containing facet. The offsets in a
-- translated support are at most eight, so rank detects them even at a wrap.
private theorem support_in_chart (hn : 8 < n) {i j : Fin n} {d : Fin 3} {k : Fin 3}
    (h : support j k ⊆ facet (D := 4) i d) :
    ∃ a : Fin 5, j = advance i a.val ∧ supportOffsets a.val k ⊆ baseFacet d := by
  have hj : j.castSucc ∈ facet (D := 4) i d := h (by
    rw [← label_zero j]
    exact Finset.mem_image_of_mem _ (left_mem_supportOffsets 0 k))
  have ha := castSucc_mem_window.mp (Finset.mem_of_mem_erase hj)
  let a : Fin 5 := ⟨rank i j, by omega⟩
  have he : advance i a.val = j := advance_rank i j
  refine ⟨a, he.symm, fun q hq => ?_⟩
  have hbounds := mem_supportOffsets_bounds hq
  have hspan := supportSpan_bounds k
  have haq : q < n := by have := a.isLt; omega
  apply (mem_facet_iff (by omega) i d haq).mp
  apply h
  rw [← he, ← map_supportOffsets]
  exact Finset.mem_image_of_mem _ hq

private theorem facet_rows (hn : 8 < n) (hper : 4 ∣ n) (i : Fin n) (d : Fin 3) :
    ∃ (j : Fin n) (deleted : Fin 3) (e : Fin n), e.val % 2 = 0 ∧
      ∀ (t : Fin n × Fin 3), support t.1 t.2 ⊆ facet (D := 4) i d →
        firstVertex t ∈ facet (D := 4) j deleted ∧
        lastVertex t ∈ facet (D := 4) j deleted ∧ lastVertex t ∈ edge e 2 := by
  let p : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  obtain ⟨shift, deleted, start, hp, htable⟩ := facet_phase p d
  refine ⟨advance i shift.val, deleted, advance i start.val, ?_, ?_⟩
  · have hphase := phase_advance hper i start.val
    change (i.val % 4 + start.val) % 2 = 0 at hp
    omega
  · rintro ⟨j, k⟩ hj
    obtain ⟨a, rfl, ha⟩ := support_in_chart hn hj
    obtain ⟨hA, hU, hB⟩ := htable a k ha
    rw [firstVertex_transport hper, lastVertex_transport hper,
      ← map_facetOffsets i (by omega), ← map_edgeOffsets]
    exact ⟨Finset.mem_image_of_mem _ hA, Finset.mem_image_of_mem _ hU,
      Finset.mem_image_of_mem _ hB⟩

private def oldRow (pick : Fin n × Fin 3 → Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    Finset (Fin (n + 1)) :=
  (Finset.univ.filter (fun t => support t.1 t.2 ⊆ s)).image pick

private theorem oldRow_mono (pick : Fin n × Fin 3 → Fin (n + 1)) : Monotone (oldRow pick) := by
  intro s t h
  exact Finset.image_subset_image (fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans h⟩)

private theorem row_nonempty (hn : 4 < n) (pick : Fin n × Fin 3 → Fin (n + 1))
    (s : OldComplement (shortGraph n) (J n)) : (oldRow pick s.val.val).Nonempty := by
  obtain ⟨t, ht⟩ := some_support hn s
  exact ⟨pick t, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

private theorem edge_card_le (i : Fin n) (k : ℕ) : (edge i k).card ≤ 2 :=
  Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (by simp))

private theorem face_of_edge (hn : 4 < n) (i : Fin n) (k : ℕ) (hk : k ≤ 4) :
    edge i k ∈ J n := by
  have hval (a : ℕ) (ha : a ≤ 4) : label i a ∈ window 4 i :=
    castSucc_mem_window.mpr (by rwa [rank_advance i (ha.trans_lt hn)])
  apply face_of_small_window (by decide : 2 ≤ 4) hn
  · exact ⟨label i 0, Finset.mem_image_of_mem _ (by simp [edgeOffsets])⟩
  · exact (edge_card_le i k).trans (by decide)
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    simp only [edgeOffsets, Nat.zero_add, Finset.mem_insert, Finset.mem_singleton] at ha
    exact hval a (by omega)

private theorem evenCycle_le (hn : 4 < n) : evenCycle n ≤ J n := by
  rintro s ⟨hne, i, hs⟩
  exact ((J n).isRelLowerSet_faces (face_of_edge hn i.val 2 (by decide))).2 hs hne

private theorem shortGraph_le (hn : 4 < n) : shortGraph n ≤ J n := by
  rintro s ⟨hne, ⟨i, k⟩, hs⟩
  exact ((J n).isRelLowerSet_faces (face_of_edge hn i (k.val + 1)
    (by have := k.isLt; omega))).2 hs hne

private theorem oldRows_land (hn : 8 < n) (hper : 4 ∣ n)
    (s : OldComplement (shortGraph n) (J n)) :
    oldRow firstVertex s.val.val ∪ oldRow lastVertex s.val.val ∈ J n ∧
      oldRow lastVertex s.val.val ∈ evenCycle n := by
  obtain ⟨_, i, d, hs⟩ := mem_cyclicStacked.mp s.val.property
  obtain ⟨j, deleted, e, he, ht⟩ := facet_rows hn hper i d
  have first_sub : oldRow firstVertex s.val.val ⊆ facet (D := 4) j deleted := by
    intro v hv
    obtain ⟨t, hm, rfl⟩ := Finset.mem_image.mp hv
    exact (ht t ((Finset.mem_filter.mp hm).2.trans hs)).1
  have last_sub : oldRow lastVertex s.val.val ⊆ facet (D := 4) j deleted := by
    intro v hv
    obtain ⟨t, hm, rfl⟩ := Finset.mem_image.mp hv
    exact (ht t ((Finset.mem_filter.mp hm).2.trans hs)).2.1
  refine ⟨mem_cyclicStacked.mpr ⟨(row_nonempty (by omega) _ s).mono Finset.subset_union_left,
    j, deleted, Finset.union_subset first_sub last_sub⟩, row_nonempty (by omega) _ s, ⟨e, he⟩, ?_⟩
  intro v hv
  obtain ⟨t, hm, rfl⟩ := Finset.mem_image.mp hv
  exact (ht t ((Finset.mem_filter.mp hm).2.trans hs)).2.2

/-- The last row of the periodic old complement fence. -/
def complementMap (hn : 8 < n) (hper : 4 ∣ n) :
    OldComplement (shortGraph n) (cyclicStacked 4 n) →o Face (cyclicStacked 4 n) :=
  ⟨fun s => ⟨_, evenCycle_le (by omega) (oldRows_land hn hper s).2⟩, fun _ _ h => oldRow_mono _ h⟩

theorem complementMap_lands (hn : 8 < n) (hper : 4 ∣ n)
    (s : OldComplement (shortGraph n) (cyclicStacked 4 n)) :
    (complementMap hn hper s).val ∈ evenCycle n :=
  (oldRows_land hn hper s).2

/-- The inclusion of the old complement is joined to the even-cycle row
by the order comparisons `s ≥ A(s) ≤ A(s) ∪ B(s) ≥ B(s)`. -/
theorem complementMap_fence (hn : 8 < n) (hper : 4 ∣ n) :
    EqvGen (· ≤ ·) (complementInclusion (shortGraph n) (cyclicStacked 4 n))
      (complementMap hn hper) := by
  let A : OldComplement (shortGraph n) (J n) →o Face (J n) :=
    ⟨fun s => ⟨_, ((J n).isRelLowerSet_faces (oldRows_land hn hper s).1).2
      Finset.subset_union_left (row_nonempty (by omega) _ s)⟩, fun _ _ h => oldRow_mono _ h⟩
  let U : OldComplement (shortGraph n) (J n) →o Face (J n) :=
    ⟨fun s => ⟨_, (oldRows_land hn hper s).1⟩, fun _ _ h =>
      Finset.union_subset_union (oldRow_mono _ h) (oldRow_mono _ h)⟩
  have cut : A ≤ complementInclusion (shortGraph n) (J n) := by
    intro s v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp ht).2 (first_mem_support t)
  have left : A ≤ U := fun _ => Finset.subset_union_left
  have right : complementMap hn hper ≤ U := fun _ => Finset.subset_union_right
  exact .trans _ _ _ (.symm _ _ (.rel _ _ cut))
    (.trans _ _ _ (.rel _ _ left) (.symm _ _ (.rel _ _ right)))

open RelativeDerivedConeColours (ImagesContiguous)
open RelativeConeNestedCarriers (NestedFaceCarriers embedded_subcone_categorical)
open RelativeConeDominatedBase (ConeCoverAt)

private def fold (v : Fin (n + 1)) : Fin (n + 1) :=
  if hv : v.val < n then
    if v.val % 2 = 0 then v else (⟨v.val, hv⟩ - (1 : Fin n)).castSucc
  else v

private def foldOffset (p a : ℕ) : ℕ := if (p + a) % 2 = 0 then a else a - 1

private theorem fold_chart (hper : 4 ∣ n) (i : Fin n) {a : ℕ} (ha : 1 ≤ a) :
    fold (label i a) = label i (foldOffset (i.val % 4) a) := by
  have hphase := phase_advance hper i a
  have hval : (label i a).val % 2 = 0 ↔ (i.val % 4 + a) % 2 = 0 := by
    change (advance i a).val % 2 = 0 ↔ _
    omega
  have hin : (label i a).val < n := (advance i a).isLt
  rw [fold, dite_eq_left hin, foldOffset]
  by_cases he : (label i a).val % 2 = 0
  · rw [ite_eq_left he, ite_eq_left (hval.mp he)]
  · rw [ite_eq_right he, ite_eq_right (fun h => he (hval.mpr h))]
    change (advance i a - 1).castSucc = (advance i (a - 1)).castSucc
    have h := advance_add i (a - 1) 1
    rw [show a - 1 + 1 = a by omega] at h
    rw [h]
    congr 1
    change (advance i (a - 1) + (1 : Fin n)) - 1 = _
    exact add_sub_cancel_right _ _

private theorem fold_edge_phases (p : Fin 4) (k : Fin 2) :
    ∃ e : Fin 4, (p.val + e.val) % 2 = 0 ∧
      foldOffset p.val 1 ∈ edgeOffsets e.val 2 ∧
      foldOffset p.val (1 + (k.val + 1)) ∈ edgeOffsets e.val 2 := by
  decide +revert

private theorem fold_edge (hn : 4 < n) (hper : 4 ∣ n) (i : Fin n) (k : Fin 2) :
    (∀ v ∈ edge i (k.val + 1), v ∈ window 4 (i - 1) ∧ fold v ∈ window 4 (i - 1)) ∧
      ∃ e : {i : Fin n // i.val % 2 = 0}, (edge i (k.val + 1)).image fold ⊆ edge e.val 2 := by
  let j := i - 1
  have hj : advance j 1 = i := by
    change (i - 1) + (1 : Fin n) = i
    exact sub_add_cancel _ _
  have hEdge := map_edgeOffsets j 1 (k.val + 1)
  rw [hj] at hEdge
  have hwindow (a : ℕ) (ha : a ≤ 4) : label j a ∈ window 4 j :=
    castSucc_mem_window.mpr (by rwa [rank_advance j (ha.trans_lt hn)])
  let p : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
  obtain ⟨e, he, hfirst, hlast⟩ := fold_edge_phases p k
  have heven : (advance j e.val).val % 2 = 0 := by
    have h := phase_advance hper j e.val
    change (j.val % 4 + e.val) % 2 = 0 at he
    omega
  have hb (a : ℕ) (ha : a ∈ edgeOffsets 1 (k.val + 1)) : 1 ≤ a ∧ a ≤ 4 := by
    simp only [edgeOffsets, Finset.mem_insert, Finset.mem_singleton] at ha
    have := k.isLt
    omega
  refine ⟨?_, ⟨⟨advance j e.val, heven⟩, ?_⟩⟩
  · rw [← hEdge]
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha₁, ha₂⟩ := hb a ha
    refine ⟨hwindow a ha₂, ?_⟩
    rw [fold_chart hper j ha₁]
    exact hwindow _ (by unfold foldOffset; split <;> omega)
  · rw [← hEdge, ← map_edgeOffsets j e.val 2]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    rw [fold_chart hper j (hb a ha).1]
    apply Finset.mem_image_of_mem
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hfirst
    · rw [Finset.mem_singleton.mp ha]
      exact hlast

private theorem fold_lands (hn : 4 < n) (hper : 4 ∣ n)
    {s : Finset (Fin (n + 1))} (hs : s ∈ shortGraph n) : s.image fold ∈ evenCycle n := by
  obtain ⟨hne, ⟨i, k⟩, hsub⟩ := hs
  obtain ⟨e, he⟩ := (fold_edge hn hper i k).2
  exact ⟨hne.image _, e, (Finset.image_subset_image hsub).trans he⟩

-- Update one source vertex at a time. Each comparison adds at most one
-- vertex to the image of a two-element source edge.
private theorem fold_chain (hn : 4 < n) (hper : 4 ∣ n) :
    ReflTransGen (ImagesContiguous (shortGraph n) (J n)) id fold := by
  let V := Fin (n + 1)
  let _ : DecidableEq V := Classical.decEq V
  let row (t : Finset V) (v : V) := if v ∈ t then fold v else v
  have hstep (a : V) (t : Finset V) :
      ImagesContiguous (shortGraph n) (J n) (row t) (row (insert a t)) := by
    intro s hs
    obtain ⟨hne, ⟨i, k⟩, hsub⟩ := hs
    change s ⊆ edge i (k.val + 1) at hsub
    have hi x (hx : x ∈ s) := (fold_edge hn hper i k).1 x (hsub hx)
    let c := s.image (row t) ∪ s.image (row (insert a t))
    change c ∈ J n
    have hc : c ⊆ insert (fold a) (s.image (row t)) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_insert_of_mem hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hxa : x = a
        · subst x
          simp [row]
        · have he : row (insert a t) x = row t x := by simp [row, Finset.mem_insert, hxa]
          rw [he]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (row t) hx)
    have supported (u : Finset V) : s.image (row u) ⊆ window 4 (i - 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      by_cases ht : x ∈ u
      · simpa [row, ht] using (hi x hx).2
      · simpa [row, ht] using (hi x hx).1
    have small : c.card ≤ 4 - 1 := by
      have h₁ := Finset.card_le_card hc
      have h₂ := Finset.card_insert_le (fold a) (s.image (row t))
      have h₃ : (s.image (row t)).card ≤ s.card := Finset.card_image_le
      have h₄ := Finset.card_le_card hsub
      have h₅ := edge_card_le i (k.val + 1)
      omega
    exact face_of_small_window (by decide) hn
      ((hne.image (row t)).mono Finset.subset_union_left)
      small (Finset.union_subset (supported t) (supported _))
  have path (t : Finset V) :
      ReflTransGen (ImagesContiguous (shortGraph n) (J n)) (row ∅) (row t) := by
    induction t using Finset.induction_on with
    | empty => exact .refl
    | insert a t _ ih => exact ih.tail (hstep a t)
  have hfirst : row ∅ = id := by funext x; simp [row]
  have hlast : row Finset.univ = fold := by funext x; simp [row]
  simpa only [hfirst, hlast] using path Finset.univ

private def anchorOffsets (p a : ℕ) : Finset ℕ :=
  if (p + a) % 4 = 0 then {a} else {a - 2, a, a + 2}

private def anchor (v : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  if hv : v.val < n then
    if v.val % 4 = 0 then {v} else
      ({0, 2, 4} : Finset ℕ).image (label (⟨v.val, hv⟩ - (2 : Fin n)))
  else {v}

private theorem advance_sub_two (i : Fin n) {a : ℕ} (ha : 2 ≤ a) :
    advance i a - 2 = advance i (a - 2) := by
  have h := advance_add i (a - 2) 2
  rw [show a - 2 + 2 = a by omega] at h
  rw [h]
  simp [advance]

private theorem anchor_chart (hper : 4 ∣ n) (i : Fin n) {a : ℕ} (ha : 2 ≤ a) :
    anchor (label i a) = (anchorOffsets (i.val % 4) a).image (label i) := by
  have hval : (label i a).val % 4 = (i.val % 4 + a) % 4 := phase_advance hper i a
  have hin : (label i a).val < n := (advance i a).isLt
  rw [anchor, dite_eq_left hin, anchorOffsets, ← hval]
  split
  · simp
  · change ({0, 2, 4} : Finset ℕ).image (label (advance i a - 2)) = _
    rw [advance_sub_two i ha]
    simp only [Finset.image_insert, Finset.image_singleton, ← label_add]
    rw [show a - 2 + 0 = a - 2 by omega, show a - 2 + 2 = a by omega,
      show a - 2 + 4 = a + 2 by omega]

private theorem anchor_mem_chart (hper : 4 ∣ n) (x : Fin n) :
    x.castSucc ∈ anchor x.castSucc := by
  let j := x - 2
  have hj : advance j 2 = x := by simp [j, advance]
  have hchart : label j 2 = x.castSucc := congrArg Fin.castSucc hj
  rw [← hchart, anchor_chart hper j (by decide)]
  apply Finset.mem_image_of_mem
  unfold anchorOffsets
  split <;> simp

private theorem anchor_face (hn : 4 < n) (hper : 4 ∣ n) (x : Fin n) :
    anchor x.castSucc ∈ J n := by
  let j := x - 2
  have hj : advance j 2 = x := by simp [j, advance]
  have hanchor := anchor_mem_chart hper x
  have hchart : label j 2 = x.castSucc := congrArg Fin.castSucc hj
  rw [← hchart, anchor_chart hper j (by decide)] at hanchor ⊢
  apply face_of_small_window (by decide) hn ⟨_, hanchor⟩
  · refine Finset.card_image_le.trans ?_
    unfold anchorOffsets
    split <;> decide
  · rw [← map_baseWindow j hn]
    apply Finset.image_subset_image
    intro a ha
    apply mem_baseWindow.mpr
    unfold anchorOffsets at ha
    split at ha
    · simp_all
    · simp at ha
      omega

private theorem anchor_phases (p : Fin 4) :
    (p.val + 2) % 2 = 0 →
    anchorOffsets p.val 2 ⊆ anchorOffsets p.val 4 ∨
      anchorOffsets p.val 4 ⊆ anchorOffsets p.val 2 := by
  decide +revert

private theorem even_edge_anchor (hper : 4 ∣ n) (i : {i : Fin n // i.val % 2 = 0}) :
    anchor i.val.castSucc ⊆ anchor (label i.val 2) ∨
      anchor (label i.val 2) ⊆ anchor i.val.castSucc := by
  let j := i.val - 2
  have hj : advance j 2 = i.val := by simp [j, advance]
  let p : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
  have hp : (p.val + 2) % 2 = 0 := by
    have he := i.property
    have h := phase_advance hper j 2
    rw [hj] at h
    change (j.val % 4 + 2) % 2 = 0
    omega
  have hx : label j 2 = i.val.castSucc := congrArg Fin.castSucc hj
  have hy : label j 4 = label i.val 2 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, label_add, hj]
  rw [← hx, ← hy, anchor_chart hper j (by decide), anchor_chart hper j (by decide)]
  exact (anchor_phases p hp).imp Finset.image_subset_image Finset.image_subset_image

private theorem evenCycle_old {s : Finset (Fin (n + 1))} (hs : s ∈ evenCycle n)
    {v : Fin (n + 1)} (hv : v ∈ s) : ∃ x : Fin n, x.castSucc = v := by
  obtain ⟨_, i, hi⟩ := hs
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hi hv)
  exact ⟨advance i.val a, ha⟩

private theorem anchors_nested (hper : 4 ∣ n) {s : Finset (Fin (n + 1))}
    (hs : s ∈ evenCycle n) {x y : Fin (n + 1)} (hx : x ∈ s) (hy : y ∈ s) :
    anchor x ⊆ anchor y ∨ anchor y ⊆ anchor x := by
  obtain ⟨_, i, hsub⟩ := hs
  have endpoints {v : Fin (n + 1)} (hv : v ∈ s) : v = i.val.castSucc ∨ v = label i.val 2 := by
    have h := hsub hv
    simpa [edge, edgeOffsets, label_zero] using h
  rcases endpoints hx with rfl | rfl
  · rcases endpoints hy with rfl | rfl
    · exact Or.inl Finset.Subset.rfl
    · exact even_edge_anchor hper i
  · rcases endpoints hy with rfl | rfl
    · exact (even_edge_anchor hper i).symm
    · exact Or.inl Finset.Subset.rfl

private def carriers {G : PreAbstractSimplicialComplex (Fin (n + 1))}
    (hn : 4 < n) (hper : 4 ∣ n) (f : Fin (n + 1) → Fin (n + 1))
    (lands : ∀ s ∈ G, s.image f ∈ evenCycle n) : NestedFaceCarriers G (J n) where
  carrier := anchor ∘ f
  face := by
    intro v hv
    obtain ⟨x, hx⟩ := evenCycle_old (lands _ hv)
      (Finset.mem_image_of_mem f (Finset.mem_singleton_self v))
    change anchor (f v) ∈ J n
    rw [← hx]
    exact anchor_face hn hper x
  nested := by
    intro s hs x hx y hy
    exact anchors_nested hper (lands _ hs) (Finset.mem_image_of_mem f hx)
      (Finset.mem_image_of_mem f hy)

private theorem carrier_select {G : PreAbstractSimplicialComplex (Fin (n + 1))}
    (hn : 4 < n) (hper : 4 ∣ n) (f : Fin (n + 1) → Fin (n + 1))
    (lands : ∀ s ∈ G, s.image f ∈ evenCycle n) (v : Fin (n + 1))
    (hv : ({v} : Finset (Fin (n + 1))) ∈ G) :
    f v ∈ (carriers hn hper f lands).carrier v := by
  obtain ⟨x, hx⟩ := evenCycle_old (lands _ hv)
    (Finset.mem_image_of_mem f (Finset.mem_singleton_self v))
  change f v ∈ anchor (f v)
  rw [← hx]
  exact anchor_mem_chart hper x

/-- The original cyclic stacked relative cone has a lower two-cover at
ordinary depth two for every period divisible by four with at least twelve vertices. -/
theorem cyclic_stacked_two_cover (hn : 8 < n) (hper : 4 ∣ n) :
    ConeCoverAt (Fin.last n) (cyclicStacked 4 n) 2 2 := by
  have hn' : 4 < n := by omega
  have fresh : D5.S3.Geometry.FiniteRelativeSimplicialCollapse.Fresh (Fin.last n) (J n) :=
    fun _ hs => apex_fresh hs
  have landsG (s : Finset (Fin (n + 1))) (hs : s ∈ shortGraph n) :
      s.image fold ∈ evenCycle n := fold_lands hn' hper hs
  have landsC (s : Finset (Fin (n + 1))) (hs : s ∈ evenCycle n) :
      s.image id ∈ evenCycle n := by simpa using hs
  have catG := embedded_subcone_categorical fresh (shortGraph_le hn') fold
    (fold_chain hn' hper) (carriers hn' hper fold landsG) (carrier_select hn' hper fold landsG)
  have catC := embedded_subcone_categorical fresh (evenCycle_le hn') id
    .refl (carriers hn' hper id landsC) (carrier_select hn' hper id landsC)
  exact two_cover_of_subcomplex_complement fresh catG catC (complementMap hn hper)
    (complementMap_fence hn hper) (complementMap_lands hn hper)

/-- The first relative derived cone on the retained cyclic stacked base
has stable category exactly two. -/
theorem cyclic_stacked_stable_category_two (hn : 8 < n) (hper : 4 ∣ n) :
    IsLeast {k : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (cyclicStacked 4 n) depth k} 2 := by
  refine ⟨⟨2, cyclic_stacked_two_cover hn hper⟩, ?_⟩
  rintro k ⟨depth, cover⟩
  exact CyclicStackedLower.two_le_cyclic_stacked_cover (by decide) hn depth k cover

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (cone)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization (contractibleSpace_relativeCone)
open BarycentricBaseRigidity (sd)
open RelativeDerivedContiguity (OutsideFace relativeDerived)

/-- The order complex is contractible, and the stable category of the
original cyclic stacked relative cone is two. -/
theorem cyclic_stacked_weak_one_and_stable_two (hn : 8 < n) (hper : 4 ∣ n) :
    let _ : DecidableEq (Fin (n + 1)) := Classical.decEq _
    let L := cone (Fin.last n) (cyclicStacked 4 n)
    let _ : Fintype (OutsideFace L (cyclicStacked 4 n)) := Fintype.ofFinite _
    let K := relativeDerived L (cyclicStacked 4 n)
    let _ : Fintype (Face K) := Fintype.ofFinite _
    ContractibleSpace (Space (sd K)) ∧
      IsLeast {k : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (cyclicStacked 4 n) depth k} 2 := by
  intro _ L _ K _
  let _ : ContractibleSpace (Space K) := contractibleSpace_relativeCone (Fin.last n) (J n)
  exact ⟨(BarycentricRealization.realizationHomeomorph K).contractibleSpace,
    cyclic_stacked_stable_category_two hn hper⟩

run_cmd do
  for decl in [``cyclic_stacked_eq_original, ``complementMap, ``complementMap_lands,
      ``complementMap_fence, ``cyclic_stacked_two_cover,
      ``cyclic_stacked_stable_category_two, ``cyclic_stacked_weak_one_and_stable_two] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedPeriodic
