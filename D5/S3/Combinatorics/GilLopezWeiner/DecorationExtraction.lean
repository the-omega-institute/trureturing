/- GID: D5/S3/Combinatorics/GilLopezWeiner/DecorationExtraction
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extraction of the decorated primitive blocks. -/

import D5.S3.Combinatorics.GilLopezWeiner.SuffixParsing
import Mathlib.Data.List.SplitLengths

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

private theorem mem_interval (lo n x : ℕ) :
    x ∈ List.range' lo n ↔ lo ≤ x ∧ x < lo + n := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    exact ⟨x - lo, by omega, by omega⟩

private theorem map_splitLengths {α β : Type*} (sizes : List ℕ) (g : α → β) (xs : List α) :
    (sizes.splitLengths xs).map (List.map g) = sizes.splitLengths (xs.map g) := by
  induction sizes generalizing xs with
  | nil => rfl
  | cons n ns ih => simp [ih, List.map_take, List.map_drop]

private theorem splitLengths_flatten {α : Type*} (xs : List (List α)) :
    (xs.map List.length).splitLengths xs.flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem word_eq_render_flatten (bs : List Block) :
    word bs = render bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change render b ++ word bs = render (b ++ bs.flatten)
    rw [ih]
    exact List.flatMap_append.symm

/-- Regroup the canonical per-entry insertion words by the primitive suffix sizes.
Empty primitive suffixes retain their slots. -/
theorem group_suffix (cut : ℕ) (suffix : List ℕ) (ss : List (List ℕ))
    (he : oldOnly cut suffix = ss.flatten) :
    ∃ (bs : List Block) (trail : List ℕ),
      bs.map blockValues = ss ∧ (∀ b ∈ bs, Valid cut b) ∧
        (∀ x ∈ trail, x < cut) ∧ word bs ++ trail = suffix := by
  cases hparse : parseSuffix cut suffix with
  | mk entries trail =>
    have hspec := parseSuffix_spec cut suffix
    rw [hparse] at hspec
    obtain ⟨hv, ht, hr⟩ := hspec
    let sizes := ss.map List.length
    let bs := sizes.splitLengths entries
    have hs : entries.map Prod.snd = ss.flatten := by
      rw [← he, ← hr]
      symm
      change (List.filter _ (render entries ++ trail)) = _
      rw [List.filter_append]
      change oldOnly cut (render entries) ++ oldOnly cut trail = _
      rw [oldOnly_render hv, low_word_oldOnly_nil ht, List.append_nil]
    have hmap : bs.map blockValues = ss := by
      change (sizes.splitLengths entries).map (List.map Prod.snd) = ss
      rw [map_splitLengths, hs]
      exact splitLengths_flatten ss
    have hflat : bs.flatten = entries := by
      apply List.flatten_splitLengths
      have hlen := congrArg List.length hmap
      have he' := congrArg List.length hs
      simpa [sizes, List.length_flatten] using he'.le
    refine ⟨bs, trail, hmap, ?_, ht, ?_⟩
    · intro b hb p hp
      apply hv p
      rw [← hflat]
      exact List.mem_flatten.mpr ⟨b, hb, hp⟩
    · rw [word_eq_render_flatten, hflat, hr]

theorem mem_separatedWords {a k n : ℕ} {w : List ℕ} :
    w ∈ separatedWords a k n ↔
      w.Perm (List.range' 1 n) ∧ ¬ Has1324 w ∧ separated a k n w := by
  classical
  simp only [separatedWords, avoidingWords, Finset.mem_filter, mem_permutationWords, and_assoc]

/-- Read the old base and its canonical primitive slots from a positive-distance
permutation of the paper's class. -/
theorem decoration_exists {a k n : ℕ} {w : List ℕ} (hk : 0 < k)
    (hw : w ∈ separatedWords a k n) :
    ∃ d : Decoration a n w, d.factors.length = k := by
  obtain ⟨hperm, hav, ha, han, hdist, hlow⟩ := mem_separatedWords.mp hw
  have hnd := hperm.nodup_iff.mpr List.nodup_range'
  have hx {x : ℕ} : x ∈ w ↔ 1 ≤ x ∧ x ≤ n := by
    rw [hperm.mem_iff, mem_interval]
    omega
  obtain ⟨before, after, hw'⟩ := List.append_of_mem (hx.mpr (by omega : 1 ≤ n ∧ n ≤ n))
  have hnb : n ∉ before := by
    intro h
    rw [hw'] at hnd
    exact (List.nodup_append.mp hnd).2.2 n h n (by simp) rfl
  have hnidx : w.idxOf n = before.length := by
    rw [hw', List.idxOf_append_of_notMem hnb, List.idxOf_cons_self, Nat.add_zero]
  have hbefore : ∀ x ∈ before, a ≤ x := by
    intro x hxb
    by_contra hxa
    have hpos := (hx.mp (hw' ▸ List.mem_append_left _ hxb)).1
    have hix := hlow x hpos (by omega)
    rw [hnidx] at hix
    rw [hw', List.idxOf_append_of_mem hxb] at hix
    have hlt := List.idxOf_lt_length_of_mem hxb
    omega
  have hab : a ∈ before := by
    by_contra hn
    have hm : before.length ≤ w.idxOf a := by
      rw [hw', List.idxOf_append_of_notMem hn]
      omega
    omega
  obtain ⟨left, middle, hb'⟩ := List.append_of_mem hab
  let p : Frame := ⟨a,n,left,middle,oldOnly a after⟩
  have hpre : framePrefix p = before ++ [n] := by
    simp [p, framePrefix, hb', List.append_assoc]
  have hpw : p.word = oldOnly a w := by
    have hf : oldOnly a before = before := by
      apply List.filter_eq_self.mpr
      simpa using hbefore
    rw [frame_word, hpre, hw']
    change before ++ [n] ++ oldOnly a after = (before ++ n :: after).filter _
    simp only [List.filter_append, show before.filter _ = before from hf,
      List.filter_cons, decide_eq_true (Nat.le_of_lt han), ite_true, List.append_assoc,
      List.singleton_append]
    rfl
  have hsub : p.word.Sublist w := hpw ▸ List.filter_sublist
  have hp : p.Valid := by
    refine ⟨han, ?_, ?_⟩
    · apply (List.perm_ext_iff_of_nodup (hsub.nodup hnd) List.nodup_range').mpr
      intro x
      rw [hpw, mem_interval]
      change x ∈ w.filter _ ↔ _
      rw [List.mem_filter, hx]
      simp only [decide_eq_true_eq]
      change (1 ≤ x ∧ x ≤ n) ∧ a ≤ x ↔ a ≤ x ∧ x < a + (n + 1 - a)
      omega
    · intro x y z t hxy hyz hzt hs
      exact hav ⟨x,y,z,t,hs.trans hsub,hxy,hyz,hzt,by omega⟩
  have hpd : p.distance = k := by
    have hnl : a ∉ left := by
      have hnd' := hnd
      rw [hw', hb'] at hnd'
      intro h
      exact (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.2 a h a (by simp) rfl
    have haidx : w.idxOf a = left.length := by
      rw [hw', List.idxOf_append_of_mem hab, hb', List.idxOf_append_of_notMem hnl,
        List.idxOf_cons_self, Nat.add_zero]
    simp [p, Frame.distance]
    rw [haidx, hnidx, hb', List.length_append, List.length_cons] at hdist
    omega
  obtain ⟨ps, ⟨hps, hc, hlen⟩, _⟩ := factorization hp
  have hsf := (factorization_suffix hps hc).1
  obtain ⟨bs, trail, hmap, hv, ht, hr⟩ := group_suffix a after (Frame.suffixBlocks ps) hsf
  refine ⟨⟨ps,bs,trail,hps,?_,hmap,hv,ht,?_⟩, hlen.trans hpd⟩
  · intro hnil
    rw [hnil, List.length_nil, hpd] at hlen
    omega
  · rw [hc, hpre, hr, hw', List.append_assoc]
    rfl


end GilLopezWeiner
