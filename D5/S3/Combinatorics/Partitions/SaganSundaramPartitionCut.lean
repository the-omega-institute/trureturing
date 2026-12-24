/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramPartitionCut
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cut and glue at the ordered block containing a marked label. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramMobiusNumbers

/-! The first prefix containing the distinguished label determines the partition cut. -/

open Finset
open scoped BigOperators

namespace SaganMobius.CutChain

variable {α : Type*} [DecidableEq α] {d : ℕ} {s p : Finset α} {a : α}

def cuts (x : CutChain d s) : Finset (Finset α) := OrderDual.ofDual x.val

/-- The prefixes ending at a block boundary, including the entire carrier. -/
def endpoints (x : CutChain d s) : Finset (Finset α) := insert s (cuts x)

private theorem valid_cut (x : CutChain d s) {q : Finset α} (hq : q ∈ cuts x) :
    q.Nonempty ∧ q ⊂ s ∧ d ∣ q.card :=
  x.property.1 q hq

private theorem endpoint_le (x : CutChain d s) {q : Finset α} (hq : q ∈ endpoints x) :
    q ⊆ s := by
  rcases mem_insert.mp hq with rfl | hq
  · exact Subset.rfl
  · exact (valid_cut x hq).2.1.le

private theorem endpoint_comparable (x : CutChain d s) {p q : Finset α}
    (hp : p ∈ endpoints x) (hq : q ∈ endpoints x) : p ⊆ q ∨ q ⊆ p := by
  rcases mem_insert.mp hp with rfl | hp
  · exact Or.inr (endpoint_le x hq)
  rcases mem_insert.mp hq with rfl | hq
  · exact Or.inl (valid_cut x hp).2.1.le
  exact x.property.2 _ hp _ hq

/-- A first endpoint containing the distinguished label. -/
def IsSplitPoint (x : CutChain d s) (a : α) (p : Finset α) : Prop :=
  p ∈ endpoints x ∧ a ∈ p ∧ ∀ q ∈ endpoints x, a ∈ q → p ⊆ q

private theorem exists_splitPoint (x : CutChain d s) (ha : a ∈ s) : ∃ p, IsSplitPoint x a p := by
  let f := (endpoints x).filter (a ∈ ·)
  have hf : f.Nonempty := ⟨s, mem_filter.mpr ⟨mem_insert_self _ _, ha⟩⟩
  have hcards : (f.image card).Nonempty := hf.image _
  obtain ⟨p, hp, he⟩ := mem_image.mp (min'_mem _ hcards)
  have hp' := mem_filter.mp hp
  refine ⟨p, hp'.1, hp'.2, ?_⟩
  intro q hq haq
  have hle : p.card ≤ q.card :=
    he.symm ▸ min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hq, haq⟩))
  rcases endpoint_comparable x hp'.1 hq with h | h
  · exact h
  · exact (eq_of_subset_of_card_le h hle).ge

private theorem splitPoint_unique {x : CutChain d s} {q : Finset α}
    (hp : IsSplitPoint x a p) (hq : IsSplitPoint x a q) : p = q :=
  (hp.2.2 q hq.1 hq.2.1).antisymm (hq.2.2 p hp.1 hp.2.1)

private theorem splitPoint_properties {x : CutChain d s} (h : IsSplitPoint x a p)
    (hd : d ∣ s.card) : a ∈ p ∧ p ⊆ s ∧ d ∣ p.card := by
  refine ⟨h.2.1, endpoint_le x h.1, ?_⟩
  rcases mem_insert.mp h.1 with rfl | hp
  · exact hd
  · exact (valid_cut x hp).2.2

/-- The left-hand cuts end strictly before the distinguished block ends. -/
def leftChain (x : CutChain d s) (_hp : p ∈ endpoints x) : CutChain d p :=
  ⟨OrderDual.toDual ((cuts x).filter (· ⊂ p)), by
    refine ⟨?_, ?_⟩
    · intro q hq
      have h := mem_filter.mp hq
      exact ⟨(valid_cut x h.1).1, h.2, (valid_cut x h.1).2.2⟩
    · intro q hq r hr
      exact x.property.2 q (mem_filter.mp hq).1 r (mem_filter.mp hr).1⟩

private theorem avoids_prefix (x : CutChain d s) (h : IsSplitPoint x a p)
    {q : Finset α} (hq : q ∈ cuts (leftChain x h.1)) : a ∉ q := by
  intro hqa
  have hm := mem_filter.mp hq
  have hh := h.2.2 q (mem_insert_of_mem hm.1) hqa
  exact hm.2.not_ge hh

private theorem remove_prefix_strict {p q r : Finset α}
    (hp : p ⊆ q) (hqr : q ⊂ r) : q \ p ⊂ r \ p := by
  have hmon := sdiff_subset_sdiff_left p hqr.le
  refine (ssubset_iff_of_subset hmon).mpr ?_
  obtain ⟨x, hxr, hxq⟩ := (ssubset_iff_of_subset hqr.le).mp hqr
  exact ⟨x, mem_sdiff.mpr ⟨hxr, fun h => hxq (hp h)⟩,
    fun h => hxq (mem_sdiff.mp h).1⟩

/-- The right-hand cuts are translated by removing the whole prefix. -/
def suffix (x : CutChain d s) (_hp : p ∈ endpoints x)
    (hd : d ∣ p.card) : CutChain d (s \ p) :=
  ⟨OrderDual.toDual (((cuts x).filter (p ⊂ ·)).image (· \ p)), by
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
      have hq' := mem_filter.mp hq
      obtain ⟨b, hxq, hxp⟩ := (ssubset_iff_of_subset hq'.2.le).mp hq'.2
      refine ⟨⟨b, mem_sdiff.mpr ⟨hxq, hxp⟩⟩,
        remove_prefix_strict hq'.2.le (valid_cut x hq'.1).2.1, ?_⟩
      rw [card_sdiff_of_subset hq'.2.le]
      exact Nat.dvd_sub (valid_cut x hq'.1).2.2 hd
    · intro q hq r hr
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hq
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hr
      exact (x.property.2 Q (mem_filter.mp hQ).1 R (mem_filter.mp hR).1).imp
        (sdiff_subset_sdiff_left p) (sdiff_subset_sdiff_left p)⟩

/-- The two pieces preserve the signed ordered-partition contribution. -/
private theorem weight_split [Fintype α] (x : CutChain d s) (h : IsSplitPoint x a p) (hd : d ∣ p.card) :
    weight x = weight (leftChain x h.1) * weight (suffix x h.1 hd) := by
  have hp : p ⊆ s := endpoint_le x h.1
  have hc : (cuts (suffix x h.1 hd)).card = ((cuts x).filter (p ⊂ ·)).card := by
    apply card_image_of_injOn
    intro q hq r hr he
    have hq' := (mem_filter.mp hq).2.le
    have hr' := (mem_filter.mp hr).2.le
    calc
      q = q \ p ∪ p := (sdiff_union_of_subset hq').symm
      _ = r \ p ∪ p := congrArg (· ∪ p) he
      _ = r := sdiff_union_of_subset hr'
  have hparts : cuts x =
      ((cuts x).filter (· ⊂ p) ∪ (cuts x).filter (p ⊂ ·)) ∪ (if p = s then ∅ else {p}) := by
    ext q
    by_cases he : p = s
    · subst p
      simp only [eq_self, ite_true, union_empty, mem_union, mem_filter]
      exact ⟨fun hq => Or.inl ⟨hq, (valid_cut x hq).2.1⟩,
        fun hh => hh.elim And.left And.left⟩
    · have hp' : p ∈ cuts x := (mem_insert.mp h.1).resolve_left he
      simp only [ite_eq_right he, mem_union, mem_filter, mem_singleton]
      constructor
      · intro hq
        rcases endpoint_comparable x (mem_insert_of_mem hq) h.1 with hqp | hpq
        · rcases hqp.eq_or_lt with heq | hlt
          · exact Or.inr heq
          · exact Or.inl (Or.inl ⟨hq, hlt⟩)
        · rcases hpq.eq_or_lt with heq | hlt
          · exact Or.inr heq.symm
          · exact Or.inl (Or.inr ⟨hq, hlt⟩)
      · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | rfl)
        · exact hq
        · exact hq
        · exact hp'
  have hdis : Disjoint ((cuts x).filter (· ⊂ p)) ((cuts x).filter (p ⊂ ·)) := by
    apply disjoint_left.mpr
    intro q hq hq'
    exact (mem_filter.mp hq).2.not_ge (mem_filter.mp hq').2.le
  have hdis' : Disjoint ((cuts x).filter (· ⊂ p) ∪ (cuts x).filter (p ⊂ ·))
      (if p = s then ∅ else {p}) := by
    by_cases he : p = s
    · simp [he]
    · rw [ite_eq_right he]
      apply disjoint_left.mpr
      intro q hq hq'
      have heq := mem_singleton.mp hq'
      subst q
      simp at hq
  have hcard := congrArg Finset.card hparts
  rw [card_union_of_disjoint hdis', card_union_of_disjoint hdis] at hcard
  have hpos : p.Nonempty := ⟨a, h.2.1⟩
  have hs : s.Nonempty := hpos.mono hp
  have htail : (s \ p).Nonempty ↔ p ≠ s := by
    rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty_iff_subset]
    exact not_congr ⟨fun h => hp.antisymm h, fun h => h ▸ Subset.rfl⟩
  unfold weight
  change (-1 : ℤ) ^ ((cuts x).card + _) =
    (-1) ^ ((cuts (leftChain x h.1)).card + _) * (-1) ^ ((cuts (suffix x h.1 hd)).card + _)
  rw [← pow_add, hc]
  change (-1 : ℤ) ^ ((cuts x).card + _) =
    (-1) ^ ((((cuts x).filter (· ⊂ p)).card + _) + (((cuts x).filter (p ⊂ ·)).card + _))
  rw [ite_eq_left hs, ite_eq_left hpos, hcard]
  by_cases he : p = s
  · simp [he]
    congr 1
    omega
  · have hy := htail.mpr he
    simp only [ite_eq_right he, card_singleton, ite_eq_left hy]
    congr 1
    omega

/-- Ordered prefixes in which the distinguished label belongs to the final block. -/
def LastBlock (d : ℕ) (p : Finset α) (a : α) :=
  {x : CutChain d p // ∀ q ∈ cuts x, a ∉ q}

private theorem lift_cut (hp : p ⊆ s) (hd : d ∣ p.card) (y : CutChain d (s \ p))
    {r : Finset α} (hr : r ∈ cuts y) :
    p ⊂ p ∪ r ∧ p ∪ r ⊂ s ∧ d ∣ (p ∪ r).card := by
  have hv := valid_cut y hr
  have hdis := (subset_sdiff.mp hv.2.1.le).2
  have hrl := hv.2.1.le.trans sdiff_subset
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hv.1
    refine (ssubset_iff_of_subset subset_union_left).mpr
      ⟨b, mem_union_right p hb, fun hb' => disjoint_left.mp hdis hb hb'⟩
  · obtain ⟨b, hb, hn⟩ := (ssubset_iff_of_subset hv.2.1.le).mp hv.2.1
    refine (ssubset_iff_of_subset (union_subset hp hrl)).mpr
      ⟨b, (mem_sdiff.mp hb).1, ?_⟩
    exact fun h => (mem_union.mp h).elim (mem_sdiff.mp hb).2 hn
  · rw [card_union_of_disjoint hdis.symm]
    exact dvd_add hd hv.2.2

private def glueCuts (x : CutChain d p) (y : CutChain d (s \ p)) :
    Finset (Finset α) :=
  cuts x ∪ (({p} : Finset (Finset α)).filter (· ≠ s)) ∪ (cuts y).image (p ∪ ·)

private theorem mem_glueCuts (x : CutChain d p) (y : CutChain d (s \ p)) {q : Finset α} :
    q ∈ glueCuts x y ↔
      q ∈ cuts x ∨ (q = p ∧ p ≠ s) ∨ ∃ r ∈ cuts y, p ∪ r = q := by
  by_cases h : q = p
  · subst q
    simp [glueCuts]
  · simp [glueCuts, h]

/-- Glue the left chain to the right chain, with a separator exactly when the suffix is nonempty. -/
def glue (hp : p ⊆ s) (ha : a ∈ p) (hd : d ∣ p.card)
    (x : LastBlock d p a) (y : CutChain d (s \ p)) : CutChain d s :=
  ⟨OrderDual.toDual (glueCuts x.val y), by
    have hp' : p.Nonempty := ⟨a, ha⟩
    have hs : ∀ q ∈ glueCuts x.val y, q.Nonempty ∧ q ⊂ s ∧ d ∣ q.card := by
      intro q hq
      rcases (mem_glueCuts _ _).mp hq with h | ⟨rfl, hne⟩ | ⟨r, hr, rfl⟩
      · have hv := valid_cut x.val h
        exact ⟨hv.1, hv.2.1.trans_le hp, hv.2.2⟩
      · exact ⟨hp', lt_of_le_of_ne hp hne, hd⟩
      · exact ⟨hp'.mono subset_union_left, (lift_cut hp hd y hr).2⟩
    refine ⟨hs, ?_⟩
    intro q hq r hr
    rcases (mem_glueCuts _ _).mp hq with hq | ⟨rfl, _⟩ | ⟨Q, hQ, rfl⟩ <;>
      rcases (mem_glueCuts _ _).mp hr with hr | ⟨rfl, _⟩ | ⟨R, hR, rfl⟩
    · exact x.val.property.2 _ hq _ hr
    · exact Or.inl (valid_cut x.val hq).2.1.le
    · exact Or.inl ((valid_cut x.val hq).2.1.le.trans subset_union_left)
    · exact Or.inr (valid_cut x.val hr).2.1.le
    · exact Or.inl Subset.rfl
    · exact Or.inl subset_union_left
    · exact Or.inr ((valid_cut x.val hr).2.1.le.trans subset_union_left)
    · exact Or.inr subset_union_left
    · exact (y.property.2 _ hQ _ hR).imp
        (fun h => union_subset subset_union_left (h.trans subset_union_right))
        (fun h => union_subset subset_union_left (h.trans subset_union_right))⟩

private theorem glue_point (hp : p ⊆ s) (ha : a ∈ p) (hd : d ∣ p.card)
    (x : LastBlock d p a) (y : CutChain d (s \ p)) :
    IsSplitPoint (glue hp ha hd x y) a p := by
  refine ⟨?_, ha, ?_⟩
  · by_cases h : p = s
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem ((mem_glueCuts _ _).mpr (Or.inr (Or.inl ⟨rfl, h⟩)))
  · intro q hq hqa
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    rcases (mem_glueCuts _ _).mp hq with hq | ⟨rfl, _⟩ | ⟨r, hr, rfl⟩
    · exact (x.property _ hq hqa).elim
    · exact Subset.rfl
    · exact subset_union_left

private theorem left_glue (hp : p ⊆ s) (ha : a ∈ p) (hd : d ∣ p.card)
    (x : LastBlock d p a) (y : CutChain d (s \ p)) :
    leftChain (glue hp ha hd x y) (glue_point hp ha hd x y).1 = x.val := by
  apply Subtype.ext
  change (glueCuts x.val y).filter (· ⊂ p) = cuts x.val
  ext q
  rw [mem_filter, mem_glueCuts]
  refine ⟨?_, fun h => ⟨Or.inl h, (valid_cut x.val h).2.1⟩⟩
  rintro ⟨hq | ⟨rfl, _⟩ | ⟨r, hr, rfl⟩, h⟩
  · exact hq
  · exact (lt_irrefl _ h).elim
  · exact (h.not_ge subset_union_left).elim

private theorem suffix_glue (hp : p ⊆ s) (ha : a ∈ p) (hd : d ∣ p.card)
    (x : LastBlock d p a) (y : CutChain d (s \ p)) :
    suffix (glue hp ha hd x y) (glue_point hp ha hd x y).1 hd = y := by
  apply Subtype.ext
  change (((glueCuts x.val y).filter (p ⊂ ·)).image (· \ p)) = cuts y
  have hcancel : ∀ r ∈ cuts y, (p ∪ r) \ p = r := fun r hr =>
    union_sdiff_cancel_left ((subset_sdiff.mp (valid_cut y hr).2.1.le).2.symm)
  ext q
  simp only [mem_image, mem_filter, mem_glueCuts]
  constructor
  · rintro ⟨r, ⟨h | ⟨rfl, _⟩ | ⟨R, hR, rfl⟩, hh⟩, rfl⟩
    · exact (hh.not_ge (valid_cut x.val h).2.1.le).elim
    · exact (lt_irrefl _ hh).elim
    · rw [hcancel R hR]
      exact hR
  · intro hq
    exact ⟨p ∪ q, ⟨Or.inr (Or.inr ⟨q, hq, rfl⟩), (lift_cut hp hd y hq).1⟩, hcancel q hq⟩

private theorem glue_split (x : CutChain d s) (h : IsSplitPoint x a p)
    (hd : d ∣ p.card) :
    glue (endpoint_le x h.1) h.2.1 hd
      ⟨leftChain x h.1, fun _ hq => avoids_prefix x h hq⟩ (suffix x h.1 hd) = x := by
  apply Subtype.ext
  change glueCuts (leftChain x h.1) (suffix x h.1 hd) = cuts x
  ext q
  rw [mem_glueCuts]
  change (q ∈ cuts (leftChain x h.1) ∨ (q = p ∧ p ≠ s) ∨
    ∃ r ∈ ((cuts x).filter (p ⊂ ·)).image (· \ p), p ∪ r = q) ↔ q ∈ cuts x
  rw [show cuts (leftChain x h.1) = (cuts x).filter (· ⊂ p) from rfl]
  simp only [mem_filter, mem_image]
  have hunion : ∀ {r : Finset α}, p ⊆ r → p ∪ (r \ p) = r := fun h =>
    (Finset.union_comm p _).trans (sdiff_union_of_subset h)
  constructor
  · rintro (⟨h, _⟩ | ⟨rfl, hn⟩ | ⟨r, ⟨R, ⟨hR, hpR⟩, rfl⟩, he⟩)
    · exact h
    · exact (mem_insert.mp h.1).resolve_left hn
    · rw [hunion hpR.le] at he
      exact he ▸ hR
  · intro hq
    rcases endpoint_comparable x (mem_insert_of_mem hq) h.1 with hqp | hpq
    · rcases hqp.eq_or_lt with heq | hlt
      · subst q
        exact Or.inr (Or.inl ⟨rfl, (valid_cut x hq).2.1.ne⟩)
      · exact Or.inl ⟨hq, hlt⟩
    · rcases hpq.eq_or_lt with heq | hlt
      · subst q
        exact Or.inr (Or.inl ⟨rfl, (valid_cut x hq).2.1.ne⟩)
      · exact Or.inr (Or.inr ⟨q \ p, ⟨q, ⟨hq, hlt⟩, rfl⟩, hunion hlt.le⟩)

/-- The possible left carriers of the cut. -/
abbrev LeftCarrier (d : ℕ) (s : Finset α) (a : α) :=
  {p : Finset α // a ∈ p ∧ p ⊆ s ∧ d ∣ p.card}

/-- The distinguished-label split is a bijection, including the terminal empty suffix. -/
noncomputable def splitEquiv (ha : a ∈ s) (hd : d ∣ s.card) :
    CutChain d s ≃ Σ p : LeftCarrier d s a, LastBlock d p.val a × CutChain d (s \ p.val) := by
  classical
  let f : CutChain d s →
      (Σ p : LeftCarrier d s a, LastBlock d p.val a × CutChain d (s \ p.val)) := fun x =>
    let p := (exists_splitPoint x ha).choose
    let h := (exists_splitPoint x ha).choose_spec
    let hp := splitPoint_properties h hd
    ⟨⟨p, hp⟩, ⟨leftChain x h.1, fun _ hq => avoids_prefix x h hq⟩, suffix x h.1 hp.2.2⟩
  let g : (Σ p : LeftCarrier d s a, LastBlock d p.val a × CutChain d (s \ p.val)) →
      CutChain d s := fun ⟨p, x, y⟩ => glue p.property.2.1 p.property.1 p.property.2.2 x y
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    exact glue_split x (exists_splitPoint x ha).choose_spec _
  · rintro ⟨⟨p, hp⟩, x, y⟩
    let z := glue hp.2.1 hp.1 hp.2.2 x y
    have aux (q : Finset α) (hq : IsSplitPoint z a q) :
        (⟨⟨q, splitPoint_properties hq hd⟩,
           ⟨leftChain z hq.1, fun _ hr => avoids_prefix z hq hr⟩,
           suffix z hq.1 (splitPoint_properties hq hd).2.2⟩ :
          Σ p : LeftCarrier d s a, LastBlock d p.val a × CutChain d (s \ p.val)) =
          ⟨⟨p, hp⟩, x, y⟩ := by
      have heq := splitPoint_unique hq (glue_point hp.2.1 hp.1 hp.2.2 x y)
      subst q
      exact Sigma.ext rfl (heq_of_eq (Prod.ext
        (Subtype.ext (left_glue hp.2.1 hp.1 hp.2.2 x y))
        (suffix_glue hp.2.1 hp.1 hp.2.2 x y)))
    exact aux _ (exists_splitPoint z ha).choose_spec

namespace LastBlock

variable [Fintype α]

noncomputable instance : Fintype (LastBlock d p a) := by
  classical
  exact Subtype.fintype _

/-- The signed number of orders of the prefix with the distinguished block last. -/
noncomputable def signedSum (d : ℕ) (p : Finset α) (a : α) : ℤ :=
  ∑ x : LastBlock d p a, weight x.val

end LastBlock

/-- The ordered Möbius number factors over actual possible left carriers. -/
theorem number_split [Fintype α] (ha : a ∈ s) (hd : d ∣ s.card)
    [Fintype (LeftCarrier d s a)] :
    number d s = ∑ p : LeftCarrier d s a,
      LastBlock.signedSum d p.val a * number d (s \ p.val) := by
  classical
  rw [number_eq_sum]
  let e := splitEquiv ha hd
  calc
    _ = ∑ z : (Σ p : LeftCarrier d s a, LastBlock d p.val a × CutChain d (s \ p.val)),
        weight z.2.1.val * weight z.2.2 := by
      apply Fintype.sum_equiv e
      intro x
      exact weight_split x (exists_splitPoint x ha).choose_spec
        (splitPoint_properties (exists_splitPoint x ha).choose_spec hd).2.2
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro p _
      rw [Fintype.sum_prod_type, LastBlock.signedSum, number_eq_sum, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]

end SaganMobius.CutChain
