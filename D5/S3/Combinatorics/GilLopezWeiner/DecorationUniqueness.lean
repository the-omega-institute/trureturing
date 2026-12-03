/- GID: D5/S3/Combinatorics/GilLopezWeiner/DecorationUniqueness
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniqueness of the decorated primitive decomposition. -/

import D5.S3.Combinatorics.GilLopezWeiner.RelabelSuffix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

private theorem split_at_letter_unique {α : Type*} [BEq α] [LawfulBEq α]
    {a : α} {l₁ l₂ r₁ r₂ : List α} (h₁ : a ∉ l₁) (h₂ : a ∉ l₂)
    (he : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hi := congrArg (List.idxOf a) he
  simp only [List.idxOf_append_of_notMem h₁, List.idxOf_append_of_notMem h₂,
    List.idxOf_cons_self, Nat.add_zero] at hi
  have hl := congrArg (List.take l₁.length) he
  conv_rhs at hl => rw [hi]
  simp only [List.take_left] at hl
  subst l₂
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left he)).2⟩

private def beforeMax (p : Frame) : List ℕ := p.left ++ p.lo :: p.middle

private theorem frame_word_max (p : Frame) :
    p.word = beforeMax p ++ p.hi :: p.suffix := by
  simp [Frame.word, beforeMax, List.append_assoc]

private theorem frame_prefix_max (p : Frame) :
    framePrefix p = beforeMax p ++ [p.hi] := by
  simp [framePrefix, beforeMax, List.append_assoc]

private theorem max_notMem {p : Frame} (hv : p.Valid) : p.hi ∉ beforeMax p := by
  intro hm
  have hn := hv.2.1.nodup_iff.mpr List.nodup_range'
  rw [frame_word_max] at hn
  exact (List.nodup_append.mp hn).2.2 p.hi hm p.hi (by simp) rfl

private theorem min_notMem {p : Frame} (hv : p.Valid) : p.lo ∉ p.left := by
  intro hm
  have hn := hv.2.1.nodup_iff.mpr List.nodup_range'
  exact (List.nodup_append.mp hn).2.2 p.lo hm p.lo (by simp) rfl

private theorem oldOnly_decorated {a n : ℕ} {w : List ℕ} (d : Decoration a n w) :
    oldOnly a (word d.blocks ++ d.trail) = (Frame.compose d.factors).suffix := by
  change (List.filter _ (word d.blocks ++ d.trail)) = _
  rw [List.filter_append]
  change oldOnly a (word d.blocks) ++ oldOnly a d.trail = _
  rw [oldOnly_word d.validBlocks, low_word_oldOnly_nil d.validTrail, List.append_nil, d.baseSuffix]

private theorem flatten_lengths_inj {α : Type*} {l₁ l₂ : List (List α)}
    (hs : l₁.flatten = l₂.flatten) (hl : l₁.map List.length = l₂.map List.length) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp_all
  | cons b bs ih =>
    cases l₂ with
    | nil => simp at hl
    | cons c cs =>
      obtain ⟨hbc, hlen⟩ := List.cons.inj hl
      have he := congrArg (List.take b.length) hs
      change (b ++ bs.flatten).take b.length = (c ++ cs.flatten).take b.length at he
      conv_rhs at he => rw [hbc]
      simp only [List.take_left] at he
      subst c
      exact congrArg (List.cons b) (ih (List.append_cancel_left hs) hlen)

/-- A permutation determines its primitive factors, its per-slot insertions,
and its trailing insertion word uniquely. -/
theorem decoration_unique {a n w} (d e : Decoration a n w) : d = e := by
  let p := Frame.compose d.factors
  let q := Frame.compose e.factors
  obtain ⟨hp, hpa, hpn, hpd⟩ := compose_valid d.validFactors d.nonempty
  obtain ⟨hq, hqa, hqn, hqd⟩ := compose_valid e.validFactors e.nonempty
  change p.Valid at hp
  change q.Valid at hq
  change p.lo = a at hpa
  change q.lo = a at hqa
  change p.hi = n at hpn
  change q.hi = n at hqn
  have hd := d.rendered
  have he := e.rendered
  change w = framePrefix p ++ _ at hd
  change w = framePrefix q ++ _ at he
  rw [frame_prefix_max, hpn, List.append_assoc, List.singleton_append] at hd
  rw [frame_prefix_max, hqn, List.append_assoc, List.singleton_append] at he
  have hnp : n ∉ beforeMax p := hpn ▸ max_notMem hp
  have hnq : n ∉ beforeMax q := hqn ▸ max_notMem hq
  obtain ⟨hpre, hsuf⟩ := split_at_letter_unique hnp hnq (hd.symm.trans he)
  have hl₁ : a ∉ p.left := hpa ▸ min_notMem hp
  have hl₂ : a ∉ q.left := hqa ▸ min_notMem hq
  have hpre' := hpre
  unfold beforeMax at hpre'
  rw [hpa, hqa] at hpre'
  obtain ⟨hl, hm⟩ := split_at_letter_unique hl₁ hl₂ hpre'
  have hps : p.suffix = q.suffix := by
    rw [← oldOnly_decorated d, ← oldOnly_decorated e, hsuf]
  have hpq : p = q := by
    have extFrame (x y : Frame) (hlo : x.lo = y.lo) (hhi : x.hi = y.hi)
        (hl : x.left = y.left) (hm : x.middle = y.middle) (hs : x.suffix = y.suffix) :
        x = y := by
      cases x
      cases y
      simp_all
    exact extFrame p q (hpa.trans hqa.symm) (hpn.trans hqn.symm) hl hm hps
  have hfactors : d.factors = e.factors := by
    obtain ⟨ps, _, hu⟩ := factorization hp
    have h₁ : d.factors = ps :=
      hu d.factors ⟨hpa.symm ▸ hpn.symm ▸ d.validFactors, rfl, hpd.symm⟩
    have h₂ : e.factors = ps :=
      hu e.factors ⟨hpa.symm ▸ hpn.symm ▸ e.validFactors, hpq.symm, hpq ▸ hqd.symm⟩
    exact h₁.trans h₂.symm
  rw [word_eq_render_flatten, word_eq_render_flatten] at hsuf
  have hvb (d : Decoration a n w) : Valid a d.blocks.flatten := by
    intro p hp
    obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hp
    exact d.validBlocks b hb p hm
  obtain ⟨hflat, htrail⟩ :=
    suffix_attachments_unique (hvb d) (hvb e) d.validTrail e.validTrail hsuf
  have hlen :
      d.blocks.map List.length = e.blocks.map List.length := by
    have halign := d.blockAlignment.trans (hfactors.symm ▸ e.blockAlignment.symm)
    simpa [List.map_map, Function.comp_def, blockValues] using
      congrArg (List.map List.length) halign
  have hblocks := flatten_lengths_inj hflat hlen
  cases d
  cases e
  simp_all

/-- The distance of a decorated permutation is its number of primitive slots.
All insertions lie after the maximum. -/
theorem Decoration.separated {a n w} (d : Decoration a n w)
    (ha : 1 ≤ a) : separated a d.factors.length n w := by
  let p := Frame.compose d.factors
  obtain ⟨hp, hpa, hpn, hpd⟩ := compose_valid d.validFactors d.nonempty
  change p.Valid at hp
  change p.lo = a at hpa
  change p.hi = n at hpn
  change p.distance = d.factors.length at hpd
  have hlt : a < n := by simpa only [hpa, hpn] using hp.1
  have h := d.rendered
  change w = framePrefix p ++ _ at h
  rw [frame_prefix_max, hpn, List.append_assoc, List.singleton_append] at h
  have hnp : n ∉ beforeMax p := hpn ▸ max_notMem hp
  have hal : a ∉ p.left := hpa ▸ min_notMem hp
  have hn : w.idxOf n = (beforeMax p).length := by
    rw [h, List.idxOf_append_of_notMem hnp, List.idxOf_cons_self, Nat.add_zero]
  have haidx : w.idxOf a = p.left.length := by
    have hle : a ∈ beforeMax p := by simp [beforeMax, hpa]
    rw [h, List.idxOf_append_of_mem hle]
    simp [beforeMax, hpa, List.idxOf_append_of_notMem hal]
  refine ⟨ha, hlt, ?_, ?_⟩
  · rw [hn, haidx, ← hpd]
    simp [beforeMax, Frame.distance]
  · intro b hb hba
    have hbpre : b ∉ beforeMax p := by
      intro hmem
      have hm := hp.2.1.mem_iff.mp
        (show b ∈ p.word by rw [frame_word_max]; exact List.mem_append_left _ hmem)
      obtain ⟨i,_,hi⟩ := List.mem_range'.mp hm
      rw [hpa] at hi
      omega
    rw [hn, h, List.idxOf_append_of_notMem hbpre, List.idxOf_cons_ne _ (by omega : n ≠ b)]
    omega


end GilLopezWeiner
