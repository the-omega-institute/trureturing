/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCovers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCovers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Covers of remainder-one ordered partitions merge exactly d consecutive separators. -/
import D5.S3.Combinatorics.Geometry.Permutohedra.OrderedPartitions
import Mathlib.Data.Nat.ModEq

namespace Rossi.RemainderOne

open Finset D5.S3.Combinatorics.Graph.PrefixHamming

variable {n d : ℕ}

def block (p : OrderedPartition n) (i : Fin (p.separators + 1)) : Finset (Fin n) :=
  univ.filter fun a => p.blockOf a = i

def Valid (d : ℕ) (p : OrderedPartition n) : Prop :=
  ∀ i, (block p i).card ≡ 1 [MOD d]

abbrev Partition (d n : ℕ) := {p : OrderedPartition n // Valid d p}

-- Use a positive-ground witness to transport the exact Rossi carrier.
def ofPartition (p : Partition d n) : CutChain n := p.val.toCuts

theorem ofPartition_injective : Function.Injective (ofPartition (n := n) (d := d)) := by
  intro p q h
  obtain ⟨a, _⟩ := p.val.onto 0
  have hn : 1 ≤ n := by have := a.isLt; omega
  exact Subtype.ext ((orderedPartitionsEquiv hn).injective h)

instance : PartialOrder (Partition d n) := PartialOrder.lift ofPartition ofPartition_injective

theorem le_iff {p q : Partition d n} : p ≤ q ↔ MergesAdjacent p.val q.val :=
  (mergesAdjacent_iff _ _).symm

theorem le_iff_cuts {p q : Partition d n} : p ≤ q ↔ q.val.toCuts.cuts ⊆ p.val.toCuts.cuts :=
  Iff.rfl

theorem sep_lt {p q : Partition d n} (h : p < q) : q.val.separators < p.val.separators := by
  have hs : q.val.toCuts.cuts ⊂ p.val.toCuts.cuts :=
    ssubset_iff_subset_not_subset.mpr ⟨le_iff_cuts.mp h.le, fun hh => h.not_ge (le_iff_cuts.mpr hh)⟩
  have hc := card_lt_card hs
  have hp := p.val.rank_toCuts
  have hq := q.val.rank_toCuts
  change (n : ℤ) - 1 - p.val.toCuts.cuts.card = (n : ℤ) - (p.val.separators + 1 : ℕ) at hp
  change (n : ℤ) - 1 - q.val.toCuts.cuts.card = (n : ℤ) - (q.val.separators + 1 : ℕ) at hq
  omega

private def fiber {k l : ℕ} (f : Fin k → Fin l) (j : Fin l) : Finset (Fin k) :=
  univ.filter fun i => f i = j

private theorem block_card_sum {p q : OrderedPartition n}
    {f : Fin (p.separators + 1) → Fin (q.separators + 1)}
    (hf : ∀ a, f (p.blockOf a) = q.blockOf a) (j : Fin (q.separators + 1)) :
    (block q j).card = ∑ i ∈ fiber f j, (block p i).card := by
  classical
  have he : (fiber f j).biUnion (block p) = block q j := by
    ext a
    simp [block, fiber, ← hf a]
  rw [← he, card_biUnion]
  intro i hi j hj hne
  exact disjoint_left.mpr (by
    intro a ha hb
    simp only [block, mem_filter, mem_univ, true_and] at ha hb
    exact hne (ha.symm.trans hb))

private theorem sum_modEq_card {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ a ∈ s, f a ≡ 1 [MOD d]) : (∑ a ∈ s, f a) ≡ s.card [MOD d] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.rfl
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.add_comm s.card 1]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private theorem coarsening_valid {p q : OrderedPartition n} (hp : Valid d p)
    {f : Fin (p.separators + 1) → Fin (q.separators + 1)}
    (hf : ∀ a, f (p.blockOf a) = q.blockOf a) :
    Valid d q ↔ ∀ j, (fiber f j).card ≡ 1 [MOD d] := by
  have hs (j : Fin (q.separators + 1)) : (block q j).card ≡ (fiber f j).card [MOD d] := by
    rw [block_card_sum hf]
    exact sum_modEq_card _ _ (fun i _ => hp i)
  exact ⟨fun h j => (hs j).symm.trans (h j), fun h j => (hs j).trans (h j)⟩

theorem count_modEq (p : Partition d n) : n ≡ p.val.separators + 1 [MOD d] := by
  let q : OrderedPartition n := ⟨0, fun _ => 0, by
    intro j
    obtain ⟨a, _⟩ := p.val.onto 0
    exact ⟨a, Fin.ext (by have := j.isLt; change 0 = j.val; omega)⟩⟩
  let f : Fin (p.val.separators + 1) → Fin (q.separators + 1) := fun _ => 0
  have h := block_card_sum (p := p.val) (q := q) (f := f) (fun _ => rfl) 0
  have h' := sum_modEq_card (d := d) (fiber f 0) (fun i => (block p.val i).card)
    (fun i _ => p.property i)
  rw [← h] at h'
  simpa [block, fiber, q, f] using h'

private theorem dvd_sep_sub {p q : Partition d n} (h : p ≤ q) :
    d ∣ p.val.separators - q.val.separators := by
  have hs : q.val.separators ≤ p.val.separators := by
    rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (sep_lt hlt).le
  have hm := (Nat.ModEq.add_right_cancel' 1) ((count_modEq q).symm.trans (count_modEq p))
  exact (Nat.modEq_iff_dvd' hs).mp hm

theorem covBy_of_drop {p q : Partition d n} (hd : 0 < d) (h : p ≤ q)
    (hgap : q.val.separators + d = p.val.separators) : p ⋖ q := by
  have hne : p ≠ q := by
    intro he
    subst q
    omega
  refine ⟨lt_of_le_of_ne h hne, ?_⟩
  intro r hpr hrq
  have hm := dvd_sep_sub hpr.le
  have ha := sep_lt hpr
  have hb := sep_lt hrq
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hm

private theorem fiber_Icc {k l : ℕ} {f : Fin k → Fin l} (hm : Monotone f)
    {j : Fin l} (hn : (fiber f j).Nonempty) :
    fiber f j = Icc ((fiber f j).min' hn) ((fiber f j).max' hn) := by
  ext i
  have hlo : f ((fiber f j).min' hn) = j := by simpa [fiber] using (fiber f j).min'_mem hn
  have hhi : f ((fiber f j).max' hn) = j := by simpa [fiber] using (fiber f j).max'_mem hn
  rw [mem_Icc]
  refine ⟨fun h => ⟨min'_le _ _ h, le_max' _ _ h⟩, fun h => ?_⟩
  apply mem_filter.mpr
  exact ⟨mem_univ _, le_antisymm (hhi ▸ hm h.2) (hlo ▸ hm h.1)⟩

end Rossi.RemainderOne

namespace Rossi.RemainderOne

open Finset D5.S3.Combinatorics.Graph.PrefixHamming

variable {n d : ℕ}

/-- Collapse the blocks with indices from i through i + t, inclusive. -/
def collapse {m : ℕ} (i t : ℕ) (h : i + t ≤ m) (a : Fin (m + 1)) :
    Fin (m - t + 1) :=
  ⟨if a.val ≤ i then a.val else if a.val ≤ i + t then i else a.val - t, by
    have ha := a.isLt
    split <;> rename_i h₁
    · omega
    · split <;> omega⟩

private theorem collapse_monotone {m i t : ℕ} (h : i + t ≤ m) : Monotone (collapse i t h) := by
  intro a b hab
  have he : a.val ≤ b.val := hab
  change (if a.val ≤ i then a.val else if a.val ≤ i + t then i else a.val - t) ≤
    (if b.val ≤ i then b.val else if b.val ≤ i + t then i else b.val - t)
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private def representative {m : ℕ} (i t : ℕ) (h : i + t ≤ m) (j : Fin (m - t + 1)) :
    Fin (m + 1) :=
  ⟨if j.val ≤ i then j.val else j.val + t, by
    have hj := j.isLt
    split <;> omega⟩

private theorem collapse_representative {m i t : ℕ} (h : i + t ≤ m) (j : Fin (m - t + 1)) :
    collapse i t h (representative i t h j) = j := by
  apply Fin.ext
  by_cases hj : j.val ≤ i
  · simp [collapse, representative, hj]
  · have h₁ : ¬j.val + t ≤ i := by omega
    have h₂ : ¬j.val + t ≤ i + t := by omega
    simp [collapse, representative, hj, h₁, h₂]

theorem collapse_eq_iff {m i t : ℕ} (h : i + t ≤ m) (a b : Fin (m + 1)) :
    collapse i t h a = collapse i t h b ↔
    a = b ∨ (i ≤ a.val ∧ a.val ≤ i + t) ∧ (i ≤ b.val ∧ b.val ≤ i + t) := by
  simp only [← Fin.val_inj, collapse]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem collapse_fiber_middle {m i t : ℕ} (h : i + t ≤ m)
    (j : Fin (m - t + 1)) (hj : j.val = i) :
    fiber (collapse i t h) j =
    Icc (⟨i, by omega⟩ : Fin (m + 1)) ⟨i+t, by omega⟩ := by
  ext a
  simp only [fiber, mem_filter, mem_univ, true_and, mem_Icc, ← Fin.val_inj, collapse, hj]
  change (if a.val ≤ i then a.val else if a.val ≤ i+t then i else a.val-t) = i ↔
    i ≤ a.val ∧ a.val ≤ i+t
  split <;> (try split) <;> omega

private theorem collapse_fiber_outside {m i t : ℕ} (h : i + t ≤ m)
    (j : Fin (m - t + 1)) (hj : j.val ≠ i) :
    fiber (collapse i t h) j = {representative i t h j} := by
  ext a
  simp only [fiber, mem_filter, mem_univ, true_and, mem_singleton]
  rw [← collapse_representative h j, collapse_eq_iff, collapse_representative h j]
  have hr : ¬(i ≤ (representative i t h j).val ∧ (representative i t h j).val ≤ i+t) := by
    simp only [representative]
    split <;> omega
  simp [hr]

private def mergeNative (p : OrderedPartition n) (i t : ℕ) (h : i + t ≤ p.separators) :
    OrderedPartition n where
  separators := p.separators - t
  blockOf a := collapse i t h (p.blockOf a)
  onto j := by
    obtain ⟨a, ha⟩ := p.onto (representative i t h j)
    exact ⟨a, by simp only [ha, collapse_representative]⟩

private theorem mergeNative_valid (p : Partition d n) (i t : ℕ) (h : i + t ≤ p.val.separators)
    (ht : d ∣ t) : Valid d (mergeNative p.val i t h) := by
  apply (coarsening_valid p.property (f := collapse i t h) (fun _ => rfl)).mpr
  intro j
  change (fiber (collapse i t h) j).card ≡ 1 [MOD d]
  by_cases hj : j.val = i
  · rw [collapse_fiber_middle h j hj, Fin.card_Icc]
    change i + t + 1 - i ≡ 1 [MOD d]
    rw [show i + t + 1 - i = t + 1 by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr ht).add_right 1
  · rw [collapse_fiber_outside h j hj, card_singleton]

def merge (p : Partition d n) (i t : ℕ) (h : i + t ≤ p.val.separators)
    (ht : d ∣ t) : Partition d n := ⟨mergeNative p.val i t h, mergeNative_valid p i t h ht⟩

theorem le_merge (p : Partition d n) (i t : ℕ) (h : i + t ≤ p.val.separators)
    (ht : d ∣ t) : p ≤ merge p i t h ht :=
  le_iff.mpr ⟨collapse i t h, collapse_monotone h,
    fun j => ⟨representative i t h j, collapse_representative h j⟩, fun _ => rfl⟩

theorem covBy_merge (p : Partition d n) (hd : 0 < d) (i : ℕ) (h : i + d ≤ p.val.separators) :
    p ⋖ merge p i d h (dvd_refl d) := by
  apply covBy_of_drop hd (le_merge p i d h (dvd_refl d))
  change p.val.separators - d + d = p.val.separators
  omega

theorem merge_le_iff {p q : Partition d n} {i t : ℕ} (h : i + t ≤ p.val.separators)
    (ht : d ∣ t) (hpq : p ≤ q)
    {f : Fin (p.val.separators + 1) → Fin (q.val.separators + 1)}
    (hf : ∀ a, f (p.val.blockOf a) = q.val.blockOf a) :
    merge p i t h ht ≤ q ↔
      ∀ a b : Fin (p.val.separators + 1), i ≤ a.val → a.val ≤ i+t →
        i ≤ b.val → b.val ≤ i+t → f a = f b := by
  constructor
  · intro hm a b ha ha' hb hb'
    obtain ⟨g, _, _, hg⟩ := le_iff.mp hm
    obtain ⟨x, hx⟩ := p.val.onto a
    obtain ⟨y, hy⟩ := p.val.onto b
    have hmap : collapse i t h a = collapse i t h b :=
      (collapse_eq_iff h a b).mpr (Or.inr ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩)
    have hxy := congrArg g hmap
    rw [← hx, ← hy] at hxy
    change g ((merge p i t h ht).val.blockOf x) = g ((merge p i t h ht).val.blockOf y) at hxy
    rw [hg, hg, ← hf, ← hf, hx, hy] at hxy
    exact hxy
  · intro hc
    obtain ⟨f', hm', _, hf'⟩ := le_iff.mp hpq
    have hff : f = f' := by
      funext a
      obtain ⟨x, rfl⟩ := p.val.onto a
      exact (hf x).trans (hf' x).symm
    have hm : Monotone f := hff ▸ hm'
    let g := fun j => f (representative i t h j)
    have hg (a : Fin (p.val.separators + 1)) : g (collapse i t h a) = f a := by
      have he := collapse_representative h (collapse i t h a)
      rcases (collapse_eq_iff h _ _).mp he with he | ⟨hs, ha⟩
      · exact congrArg f he
      · exact hc _ _ hs.1 hs.2 ha.1 ha.2
    have hgm : Monotone g := by
      intro a b hab
      apply hm
      change (if a.val ≤ i then a.val else a.val+t) ≤ (if b.val ≤ i then b.val else b.val+t)
      have ha : a.val ≤ b.val := hab
      split <;> split <;> omega
    apply le_iff.mpr
    refine ⟨g, hgm, ?_, fun a => (hg (p.val.blockOf a)).trans (hf a)⟩
    intro j
    obtain ⟨a, rfl⟩ := q.val.onto j
    exact ⟨collapse i t h (p.val.blockOf a), (hg _).trans (hf a)⟩

end Rossi.RemainderOne

namespace Rossi.RemainderOne
open Finset D5.S3.Combinatorics.Graph.PrefixHamming
variable {n d : ℕ}

theorem fiber_span {p q : Partition d n}
    {f : Fin (p.val.separators + 1) → Fin (q.val.separators + 1)}
    (hf : ∀ a, f (p.val.blockOf a) = q.val.blockOf a) (hm : Monotone f)
    {a b : Fin (p.val.separators + 1)} (he : f a = f b) :
    ∃ lo hi : Fin (p.val.separators + 1),
      (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ b ∧ b ≤ hi) ∧ d ∣ hi.val - lo.val ∧
      ∀ x, lo ≤ x → x ≤ hi → f x = f a := by
  have ha : a ∈ fiber f (f a) := by simp [fiber]
  have hb : b ∈ fiber f (f a) := by simp [fiber, he]
  let s := fiber f (f a)
  let lo := s.min' ⟨a, ha⟩
  let hi := s.max' ⟨a, ha⟩
  have hal : lo ≤ a := min'_le s _ ha
  have hbh : b ≤ hi := le_max' s _ hb
  have hle : lo.val ≤ hi.val := show lo ≤ hi from hal.trans (le_max' s _ ha)
  have hs := (coarsening_valid p.property hf).mp q.property (f a)
  have hs' : s = Icc lo hi := fiber_Icc hm ⟨a, ha⟩
  change s.card ≡ 1 [MOD d] at hs
  rw [hs', Fin.card_Icc] at hs
  have he' : hi.val + 1 - lo.val = hi.val - lo.val + 1 := by omega
  rw [he'] at hs
  exact ⟨lo, hi, ⟨hal, le_max' s _ ha⟩, ⟨min'_le s _ hb, hbh⟩, Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hs),
    fun x hxl hxh => (mem_filter.mp (hs'.symm ▸ mem_Icc.mpr ⟨hxl, hxh⟩ : x ∈ s)).2⟩

theorem exists_merge_below {p q : Partition d n} (hd : 0 < d) (hpq : p < q) :
    ∃ (i : ℕ) (h : i + d ≤ p.val.separators), merge p i d h (dvd_refl d) ≤ q := by
  obtain ⟨f, hm, _, hf⟩ := le_iff.mp hpq.le
  have hni : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at hc
    have := sep_lt hpq
    omega
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hni
  have ordered :
      ∃ a b : Fin (p.val.separators+1), a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  obtain ⟨a, b, hab', he⟩ := ordered
  obtain ⟨lo, hi, ⟨hlo, _⟩, ⟨_, hhi⟩, hdvd, hh⟩ := fiber_span hf hm he
  have hspace : d ≤ hi.val - lo.val := by
    apply Nat.le_of_dvd _ hdvd
    have hlo' : lo.val ≤ a.val := hlo
    have hhi' : b.val ≤ hi.val := hhi
    have hab'' : a.val < b.val := hab'
    omega
  have hbound : lo.val + d ≤ p.val.separators := by have := hi.isLt; omega
  refine ⟨lo.val, hbound, (merge_le_iff hbound (dvd_refl d) hpq.le hf).mpr ?_⟩
  intro x y hxl hxu hyl hyu
  exact (hh x hxl (by change x.val ≤ hi.val; omega)).trans
    (hh y hyl (by change y.val ≤ hi.val; omega)).symm

def liftCut {m : ℕ} (i t : ℕ) (h : i + t ≤ m) (j : Fin (m-t)) : Fin m :=
  ⟨if j.val < i then j.val else j.val + t, by
    have := j.isLt
    split <;> omega⟩

theorem cut_merge (p : Partition d n) {i t : ℕ} (h : i+t ≤ p.val.separators) (ht : d ∣ t)
    (j : Fin (p.val.separators-t)) :
    (merge p i t h ht).val.cut j = p.val.cut (liftCut i t h j) := by
  ext a
  simp only [OrderedPartition.cut, mem_filter, mem_univ, true_and]
  change (if (p.val.blockOf a).val ≤ i then (p.val.blockOf a).val
      else if (p.val.blockOf a).val ≤ i+t then i else (p.val.blockOf a).val-t) ≤ j.val ↔
    (p.val.blockOf a).val ≤ (if j.val < i then j.val else j.val+t)
  split <;> (try split) <;> (try split) <;> omega

theorem cut_retained {p : Partition d n} {i t : ℕ} (h : i+t ≤ p.val.separators)
    (ht : d ∣ t) (k : Fin p.val.separators) :
    p.val.cut k ∈ (merge p i t h ht).val.toCuts.cuts ↔ k.val < i ∨ i+t ≤ k.val := by
  change p.val.cut k ∈ univ.image (merge p i t h ht).val.cut ↔ _
  constructor
  · intro hk
    obtain ⟨j, _, hj⟩ := mem_image.mp hk
    change Fin (p.val.separators-t) at j
    have hj' := (cut_merge p h ht j).symm.trans hj
    have hke := congrArg Fin.val (p.val.cut_strictMono.injective hj')
    dsimp [liftCut] at hke
    split at hke <;> omega
  · intro hk
    let j : Fin (p.val.separators-t) := ⟨if k.val < i then k.val else k.val-t, by
      have := k.isLt
      split <;> omega⟩
    refine mem_image.mpr ⟨j, mem_univ _, (cut_merge p h ht j).trans ?_⟩
    congr 1
    apply Fin.ext
    change (if j.val < i then j.val else j.val+t) = k.val
    by_cases hki : k.val < i
    · have hjk : j.val = k.val := by simp [j, hki]
      simp [hjk, hki]
    · have hjk : j.val = k.val-t := by simp [j, hki]
      have : ¬k.val-t < i := by omega
      simp [hjk, this]
      omega

theorem covBy_iff_merge {p q : Partition d n} (hd : 0 < d) :
    p ⋖ q ↔ ∃! i : ℕ, ∃ h : i + d ≤ p.val.separators,
      q = merge p i d h (dvd_refl d) := by
  constructor
  · intro hc
    obtain ⟨i, hi, h⟩ := exists_merge_below hd hc.lt
    have hq := (h.eq_or_lt.resolve_right (fun hlt => hc.2 (covBy_merge p hd i hi).lt hlt)).symm
    refine ⟨i, ⟨hi, hq⟩, ?_⟩
    rintro j ⟨hj, hq'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hji | hij
    · let k : Fin p.val.separators := ⟨j, by omega⟩
      have hmem := (cut_retained hi (dvd_refl d) k).mpr (Or.inl hji)
      rw [← hq, hq'] at hmem
      rcases (cut_retained hj (dvd_refl d) k).mp hmem with h | h <;> dsimp [k] at h <;> omega
    · let k : Fin p.val.separators := ⟨i, by omega⟩
      have hmem := (cut_retained hj (dvd_refl d) k).mpr (Or.inl hij)
      rw [← hq', hq] at hmem
      rcases (cut_retained hi (dvd_refl d) k).mp hmem with h | h <;> dsimp [k] at h <;> omega
  · rintro ⟨i, ⟨hi, rfl⟩, _⟩
    exact covBy_merge p hd i hi

theorem merge_le_merge_of_contains (p : Partition d n) {i j t u : ℕ}
    (ha : i+t ≤ p.val.separators) (hb : j+u ≤ p.val.separators)
    (ht : d ∣ t) (hu : d ∣ u) (h₁ : j ≤ i) (h₂ : i+t ≤ j+u) :
    merge p i t ha ht ≤ merge p j u hb hu := by
  apply le_iff_cuts.mpr
  intro c hc
  have hcp := le_iff_cuts.mp (le_merge p j u hb hu) hc
  obtain ⟨k, _, rfl⟩ := mem_image.mp hcp
  have hk := (cut_retained hb hu k).mp hc
  apply (cut_retained ha ht k).mpr
  omega

end Rossi.RemainderOne
