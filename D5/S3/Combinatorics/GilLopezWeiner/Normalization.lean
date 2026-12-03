/- GID: D5/S3/Combinatorics/GilLopezWeiner/Normalization
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recovery of normalized slots from a decoration. -/

import D5.S3.Combinatorics.GilLopezWeiner.Recomposition

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

private theorem word_unshift (p : Frame) (offset : ℕ) :
    (p.unshift offset).word = p.word.map (· - offset) := by
  simp [Frame.word, Frame.unshift]

private theorem valid_unshift {p : Frame} (hp : p.Valid) {offset : ℕ}
    (hoff : offset ≤ p.lo) : (p.unshift offset).Valid := by
  have hlt := hp.1
  have hlen : p.hi - offset + 1 - (p.lo - offset) = p.hi + 1 - p.lo := by omega
  refine ⟨by simp [Frame.unshift]; omega, ?_, ?_⟩
  · have h := hp.2.1.map (· - offset)
    rw [List.map_sub_range' hoff] at h
    rw [word_unshift]; simpa only [Frame.unshift, hlen] using h
  · intro a b c d hac hcb hbd hw
    have h := hw.map (offset + ·)
    rw [word_unshift, List.map_map] at h
    have he : p.word.map ((offset + ·) ∘ (· - offset)) = p.word := by
      conv_rhs => rw [← List.map_id p.word]
      apply List.map_congr_left
      intro x hx
      have hr := hp.2.1.mem_iff.mp hx
      obtain ⟨i, _, hi⟩ := List.mem_range'.mp hr
      change offset + (x - offset) = x
      omega
    rw [he] at h
    exact hp.2.2 (Nat.add_lt_add_left hac _) (Nat.add_lt_add_left hcb _) (Nat.add_lt_add_left hbd _) h

private theorem shift_unshift {p : Frame} (hp : p.Valid) {offset : ℕ}
    (hoff : offset ≤ p.lo) : (p.unshift offset).shift offset = p := by
  have hmap {w : List ℕ} (hmem : ∀ x ∈ w, x ∈ p.word) :
      (w.map (· - offset)).map (offset + ·) = w := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    apply List.map_congr_left
    intro x hx
    obtain ⟨i, _, hi⟩ := List.mem_range'.mp (hp.2.1.mem_iff.mp (hmem x hx))
    change offset + (x - offset) = x
    omega
  have hl := hmap (w := p.left) (by intro x hx; simp [Frame.word, hx])
  have hm := hmap (w := p.middle) (by intro x hx; simp [Frame.word, hx])
  have hs := hmap (w := p.suffix) (by intro x hx; simp [Frame.word, hx])
  have hlt := hp.1
  have he₁ : offset + (p.lo - offset) = p.lo := by omega
  have he₂ : offset + (p.hi - offset) = p.hi := by omega
  cases p
  simp only [Frame.unshift, Frame.shift] at *
  rw [he₁, he₂, hl, hm, hs]

private theorem zip_map_projections {α β : Type*} (xs : List (α × β)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [ih]

private def normalizeSlot {cut : ℕ} (p : Frame) (b : Block)
    (hl : 1 ≤ p.lo) (hp : p.Primitive) (hb : Valid cut b)
    (ha : blockValues b = p.suffix) : NormalizedSlot cut where
  primitive := p.unshift (p.lo - 1)
  words := b.map Prod.fst
  validPrimitive := ⟨valid_unshift hp.1 (by omega), by simp [Frame.unshift, hp.2]⟩
  normalized := by
    change p.lo - (p.lo - 1) = 1
    omega
  lengths := by
    change (b.map Prod.fst).length = (p.suffix.map (· - (p.lo - 1))).length
    simpa [blockValues] using congrArg List.length ha
  validWords := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact (hb p hp).2

private theorem normalizeSlot_at {cut : ℕ} (p : Frame) (b : Block)
    (hl : 1 ≤ p.lo) (hp : p.Primitive) (hb : Valid cut b)
    (ha : blockValues b = p.suffix) :
    let s := normalizeSlot p b hl hp hb ha
    s.frameAt p.lo = p ∧ s.blockAt p.lo = b ∧ p.lo + s.span = p.hi := by
  dsimp only
  have hf := shift_unshift hp.1 (by omega : p.lo - 1 ≤ p.lo)
  refine ⟨hf, ?_, ?_⟩
  · unfold NormalizedSlot.blockAt
    rw [show (normalizeSlot p b hl hp hb ha).frameAt p.lo = p from hf, ← ha]
    exact zip_map_projections b
  · have hlt := hp.1.1
    change p.lo + (p.hi - (p.lo - 1) - 1) = p.hi
    omega

theorem suffixBlocks_eq_reverse (ps : List Frame) :
    Frame.suffixBlocks ps = (ps.map Frame.suffix).reverse := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Frame.suffixBlocks, ih]

private theorem normalize_forward {cut lo hi : ℕ} {ps : List Frame} {bs : List Block}
    (hlo : 1 ≤ lo) (hf : Frame.Factors lo hi ps)
    (ha : bs.map blockValues = ps.map Frame.suffix) (hb : ∀ b ∈ bs, Valid cut b) :
    ∃ ss : List (NormalizedSlot cut), slotsFactors lo ss = ps ∧
      slotsBlocks lo ss = bs.reverse ∧ lo + slotsSpan ss = hi := by
  induction ps generalizing lo bs with
  | nil =>
    have hbs : bs = [] := by simpa using ha
    exact ⟨[], rfl, by simp [hbs, slotsBlocks], by simpa [slotsSpan, Frame.Factors] using hf⟩
  | cons p ps ih =>
    cases bs with
    | nil => simp at ha
    | cons b bs =>
      obtain ⟨hplo, hp, hps⟩ := hf
      obtain ⟨hbval, hbs⟩ := List.cons.inj ha
      have hpl : 1 ≤ p.lo := hplo.symm ▸ hlo
      let s := normalizeSlot p b hpl hp (hb b (by simp)) hbval
      obtain ⟨hsframe, hsblock, hspan⟩ := normalizeSlot_at p b hpl hp (hb b (by simp)) hbval
      change s.frameAt p.lo = p at hsframe
      change s.blockAt p.lo = b at hsblock
      change p.lo + s.span = p.hi at hspan
      obtain ⟨ss,hssf,hssb,hssspan⟩ :=
        ih (by have := hp.1.1; omega : 1 ≤ p.hi) hps hbs
          (fun b h => hb b (List.mem_cons_of_mem _ h))
      refine ⟨s :: ss, ?_, ?_, ?_⟩
      · simp [slotsFactors, ← hplo, hsframe, hspan, hssf]
      · simp [slotsBlocks, ← hplo, hsblock, hspan, hssb]
      · change lo + (s.span + slotsSpan ss) = hi
        rw [← hplo, ← Nat.add_assoc, hspan, hssspan]

/-- Standardization subtracts each primitive's offset, retaining all its attachments.
Rebuilding restores the original factors, blocks and maximum. -/
theorem Decoration.normalize {a n w} (d : Decoration a n w) (ha : 1 ≤ a) :
    ∃ ss : List (NormalizedSlot a), slotsFactors a ss = d.factors ∧
      slotsBlocks a ss = d.blocks ∧ a + slotsSpan ss = n := by
  have halign := congrArg List.reverse d.blockAlignment
  rw [suffixBlocks_eq_reverse, List.reverse_reverse, ← List.map_reverse] at halign
  obtain ⟨ss,hf,hb,hn⟩ :=
    normalize_forward ha d.validFactors halign (by simpa using d.validBlocks)
  exact ⟨ss,hf,by simpa using hb,hn⟩


end GilLopezWeiner
