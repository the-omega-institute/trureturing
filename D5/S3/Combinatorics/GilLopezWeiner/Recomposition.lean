/- GID: D5/S3/Combinatorics/GilLopezWeiner/Recomposition
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recomposing decorated permutation words from normalized slots. -/

import D5.S3.Combinatorics.GilLopezWeiner.DecorationUniqueness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

/-- One paper-normalized primitive with one insertion word per suffix letter. -/
structure NormalizedSlot (cut : ℕ) where
  primitive : Frame
  words : List (List ℕ)
  validPrimitive : primitive.Primitive
  normalized : primitive.lo = 1
  lengths : words.length = primitive.suffix.length
  validWords : ∀ u ∈ words, ∀ x ∈ u, x < cut

def NormalizedSlot.span {cut : ℕ} (s : NormalizedSlot cut) : ℕ := s.primitive.hi - 1

def NormalizedSlot.frameAt {cut : ℕ} (s : NormalizedSlot cut) (lo : ℕ) : Frame :=
  s.primitive.shift (lo - 1)

def NormalizedSlot.blockAt {cut : ℕ} (s : NormalizedSlot cut) (lo : ℕ) : Block :=
  s.words.zip (s.frameAt lo).suffix

def NormalizedSlot.isMarked {cut : ℕ} (s : NormalizedSlot cut) : Bool :=
  s.words.any fun u => !u.isEmpty

private theorem NormalizedSlot.bounds {cut lo : ℕ} (s : NormalizedSlot cut) (hlo : 1 ≤ lo) :
    (s.frameAt lo).lo = lo ∧ (s.frameAt lo).hi = lo + s.span := by
  have hpos := s.validPrimitive.1.1
  simp only [NormalizedSlot.frameAt, Frame.shift, NormalizedSlot.span, s.normalized] at *
  omega

private theorem NormalizedSlot.primitiveAt {cut : ℕ} (s : NormalizedSlot cut) (lo : ℕ) :
    (s.frameAt lo).Primitive :=
  ⟨shift_valid s.validPrimitive.1 _, by simp [NormalizedSlot.frameAt, Frame.shift, s.validPrimitive.2]⟩

private theorem zip_projections {α β : Type*} {xs : List α} {ys : List β}
    (h : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨hfst,hsnd⟩ := ih h
      simp [hfst,hsnd]

theorem NormalizedSlot.block_projections {cut lo : ℕ} (s : NormalizedSlot cut) :
    (s.blockAt lo).map Prod.fst = s.words ∧ blockValues (s.blockAt lo) = (s.frameAt lo).suffix := by
  apply zip_projections
  simpa [NormalizedSlot.frameAt, Frame.shift] using s.lengths

theorem NormalizedSlot.marked_block {cut lo : ℕ} (s : NormalizedSlot cut) :
    marked (s.blockAt lo) = s.isMarked := by
  unfold marked NormalizedSlot.isMarked
  rw [← (s.block_projections (lo := lo)).1, List.any_map]
  rfl

theorem NormalizedSlot.block_valid {cut lo : ℕ} (s : NormalizedSlot cut)
    (hcut : cut ≤ lo) (hlo : 1 ≤ lo) : Valid cut (s.blockAt lo) := by
  intro p hp
  obtain ⟨hfst,hsnd⟩ := s.block_projections (lo := lo)
  have hu : p.1 ∈ s.words := hfst ▸ List.mem_map_of_mem hp
  have hv : p.2 ∈ (s.frameAt lo).suffix := hsnd ▸ List.mem_map_of_mem hp
  have hw : p.2 ∈ (s.frameAt lo).word := by simp [Frame.word, hv]
  obtain ⟨i, _, he⟩ := List.mem_range'.mp ((s.primitiveAt lo).1.2.1.mem_iff.mp hw)
  have hlo' := (s.bounds hlo).1
  exact ⟨by omega, s.validWords p.1 hu⟩

def slotsSpan {cut : ℕ} (slots : List (NormalizedSlot cut)) : ℕ :=
  (slots.map NormalizedSlot.span).sum

def slotsFactors {cut : ℕ} (lo : ℕ) : List (NormalizedSlot cut) → List Frame
  | [] => []
  | s :: ss => s.frameAt lo :: slotsFactors (lo + s.span) ss

def slotsBlocks {cut : ℕ} (lo : ℕ) : List (NormalizedSlot cut) → List Block
  | [] => []
  | s :: ss => slotsBlocks (lo + s.span) ss ++ [s.blockAt lo]

def slotsLows {cut : ℕ} : List (NormalizedSlot cut) → List ℕ
  | [] => []
  | s :: ss => slotsLows ss ++ s.words.flatten

theorem slotsFactors_length {cut lo : ℕ} (ss : List (NormalizedSlot cut)) :
    (slotsFactors lo ss).length = ss.length := by
  induction ss generalizing lo with
  | nil => rfl
  | cons s ss ih => simp [slotsFactors, ih]

theorem slotsFactors_valid {cut lo : ℕ} (hlo : 1 ≤ lo) (ss : List (NormalizedSlot cut)) :
    Frame.Factors lo (lo + slotsSpan ss) (slotsFactors lo ss) := by
  induction ss generalizing lo with
  | nil => simp [slotsFactors, slotsSpan, Frame.Factors]
  | cons s ss ih =>
    obtain ⟨hl,hh⟩ := s.bounds hlo
    refine ⟨hl, s.primitiveAt lo, ?_⟩
    rw [hh]
    simpa [slotsSpan, Nat.add_assoc] using ih (show 1 ≤ lo + s.span by omega)

theorem slots_alignment {cut lo : ℕ} (ss : List (NormalizedSlot cut)) :
    (slotsBlocks lo ss).map blockValues = Frame.suffixBlocks (slotsFactors lo ss) := by
  induction ss generalizing lo with
  | nil => rfl
  | cons s ss ih => simp [slotsBlocks, slotsFactors, Frame.suffixBlocks, ih, (s.block_projections).2]

theorem slotsBlocks_valid {cut lo : ℕ} (hcut : cut ≤ lo) (hlo : 1 ≤ lo)
    (ss : List (NormalizedSlot cut)) : ∀ b ∈ slotsBlocks lo ss, Valid cut b := by
  induction ss generalizing lo with
  | nil => simp [slotsBlocks]
  | cons s ss ih =>
    intro b hb
    simp only [slotsBlocks, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ih (by omega) (by omega) b hb
    · exact s.block_valid hcut hlo

def slotsWord {cut : ℕ} (ss : List (NormalizedSlot cut)) (trail : List ℕ) : List ℕ :=
  match ss with
  | [] => cut :: trail
  | _ :: _ => framePrefix (Frame.compose (slotsFactors cut ss)) ++ (word (slotsBlocks cut ss) ++ trail)

/-- Recompose with the shared-endpoint product and keep the marked attachments. -/
def slotsDecoration {cut : ℕ} (ha : 1 ≤ cut) (ss : List (NormalizedSlot cut)) (hne : ss ≠ [])
    (trail : List ℕ) (ht : ∀ x ∈ trail, x < cut) :
    Decoration cut (cut + slotsSpan ss) (slotsWord ss trail) where
  factors := slotsFactors cut ss
  blocks := slotsBlocks cut ss
  trail := trail
  validFactors := slotsFactors_valid ha ss
  nonempty := by
    cases ss with
    | nil => contradiction
    | cons s ss => simp [slotsFactors]
  blockAlignment := slots_alignment ss
  validBlocks := slotsBlocks_valid (Nat.le_refl _) ha ss
  validTrail := ht
  rendered := by
    cases ss with
    | nil => contradiction
    | cons s ss => rfl

private def onlyLows (cut : ℕ) (w : List ℕ) : List ℕ :=
  w.filter (fun x => !decide (cut ≤ x))

private theorem render_lows {cut : ℕ} {b : Block} (hv : Valid cut b) :
    onlyLows cut (render b) = (b.map Prod.fst).flatten := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    have hp := hv p (by simp)
    have hs := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    have hu : onlyLows cut p.1 = p.1 := by
      apply List.filter_eq_self.mpr
      intro x hx
      simp [Nat.not_le.mpr (hp.2 x hx)]
    change onlyLows cut ((p.1 ++ [p.2]) ++ render b) = _
    simp only [onlyLows, List.filter_append] at hu hs ⊢
    simp [hu, hs, hp.1]

private theorem slotsBlocks_lows {cut lo : ℕ} (hcut : cut ≤ lo) (hlo : 1 ≤ lo)
    (ss : List (NormalizedSlot cut)) :
    onlyLows cut (word (slotsBlocks lo ss)) = slotsLows ss := by
  induction ss generalizing lo with
  | nil => rfl
  | cons s ss ih =>
    have hfilter := ih (lo := lo + s.span) (by omega) (by omega)
    have hb := render_lows (s.block_valid hcut hlo)
    rw [(s.block_projections (lo := lo)).1] at hb
    change onlyLows cut (word (slotsBlocks (lo + s.span) ss ++ [s.blockAt lo])) = _
    simp only [word, List.flatMap_append, List.flatMap_singleton, onlyLows, List.filter_append,
      slotsLows]
    exact congrArg₂ List.append hfilter hb

/-- Recomposition uses each value of the total alphabet exactly once when
the insertion words and final word use each low value exactly once. -/
theorem slotsWord_perm {cut : ℕ} (ha : 1 ≤ cut) (ss : List (NormalizedSlot cut))
    (trail : List ℕ) (ht : ∀ x ∈ trail, x < cut)
    (hlow : (slotsLows ss ++ trail).Perm (List.range' 1 (cut - 1))) :
    (slotsWord ss trail).Perm (List.range' 1 (cut + slotsSpan ss)) := by
  let n := cut + slotsSpan ss
  have hsum : cut - 1 + (n + 1 - cut) = n := by
    dsimp [n]
    omega
  have halph : List.range' 1 (cut - 1) ++ List.range' cut (n + 1 - cut) =
      List.range' 1 n := by
    have he : 1 + (cut - 1) = cut := by omega
    simpa only [he, hsum] using
      (List.range'_append_1 (s := 1) (m := cut - 1) (n := n + 1 - cut))
  cases ss with
  | nil =>
    have hc : slotsWord ([] : List (NormalizedSlot cut)) trail = cut :: trail := rfl
    rw [hc, ← show n = cut + slotsSpan ([] : List (NormalizedSlot cut)) from rfl, ← halph]
    have hn : n = cut := Nat.add_zero _
    have hh : n + 1 - cut = 1 := by omega
    rw [hh]
    change (cut :: trail).Perm (List.range' 1 (cut - 1) ++ [cut])
    refine (hlow.cons cut).trans ?_
    exact List.perm_append_comm (l₁ := [cut])
  | cons s ss =>
    let ds := slotsDecoration ha (s :: ss) (by simp) trail ht
    let p := Frame.compose ds.factors
    obtain ⟨hp, hlo, hhi, _⟩ := compose_valid ds.validFactors ds.nonempty
    change p.Valid at hp
    change p.lo = cut at hlo
    change p.hi = n at hhi
    have hu : ∀ x ∈ framePrefix p, cut ≤ x := by
      intro x hx
      have hxw : x ∈ p.word := by rw [frame_word]; exact List.mem_append_left _ hx
      obtain ⟨i, _, he⟩ := List.mem_range'.mp (hp.2.1.mem_iff.mp hxw)
      omega
    have hpre : oldOnly cut (framePrefix p) = framePrefix p :=
      List.filter_eq_self.mpr (by simpa using hu)
    have hpre' : onlyLows cut (framePrefix p) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [hu x hx]
    have htrail : onlyLows cut trail = trail := by
      apply List.filter_eq_self.mpr
      intro x hx
      simp [Nat.not_le.mpr (ht x hx)]
    have he : slotsWord (s :: ss) trail =
        framePrefix p ++ (word ds.blocks ++ trail) := ds.rendered
    have hfloor : oldOnly cut (slotsWord (s :: ss) trail) = p.word := by
      rw [he, frame_word]
      change (List.filter _ (framePrefix p ++ (word ds.blocks ++ trail))) = _
      rw [List.filter_append, List.filter_append]
      change oldOnly cut (framePrefix p) ++ (oldOnly cut (word ds.blocks) ++ oldOnly cut trail) = _
      rw [hpre, oldOnly_word ds.validBlocks, low_word_oldOnly_nil ht, List.append_nil, ds.baseSuffix]
    have hbelow : onlyLows cut (slotsWord (s :: ss) trail) = slotsLows (s :: ss) ++ trail := by
      rw [he]
      unfold onlyLows
      rw [List.filter_append, List.filter_append]
      change onlyLows cut (framePrefix p) ++ (onlyLows cut (word ds.blocks) ++ onlyLows cut trail) = _
      rw [hpre', List.nil_append, htrail]
      rw [show ds.blocks = slotsBlocks cut (s :: ss) from rfl, slotsBlocks_lows (Nat.le_refl cut) ha]
    have hpart := List.filter_append_perm (fun x => decide (cut ≤ x)) (slotsWord (s :: ss) trail)
    change (oldOnly cut (slotsWord (s :: ss) trail) ++
      onlyLows cut (slotsWord (s :: ss) trail)).Perm _ at hpart
    rw [hfloor, hbelow] at hpart
    have hbase := hp.2.1
    change p.lo = cut at hlo
    change p.hi = n at hhi
    change p.word.Perm (List.range' p.lo (p.hi + 1 - p.lo)) at hbase
    rw [hlo, hhi] at hbase
    rw [← halph]
    exact hpart.symm.trans (List.perm_append_comm.trans (hlow.append hbase))

/-- A recomposed positive-distance word with the appropriate pattern test is
counted by the actual finite set of permutations. -/
theorem slotsWord_mem {cut : ℕ} (ha : 1 ≤ cut) (ss : List (NormalizedSlot cut)) (hne : ss ≠ [])
    (trail : List ℕ) (ht : ∀ x ∈ trail, x < cut)
    (hlow : (slotsLows ss ++ trail).Perm (List.range' 1 (cut - 1)))
    (hav : ¬ Has1324 (word ((slotsBlocks cut ss).filter marked) ++ trail)) :
    slotsWord ss trail ∈ separatedWords cut ss.length (cut + slotsSpan ss) := by
  let d := slotsDecoration ha ss hne trail ht
  apply mem_separatedWords.mpr
  refine ⟨slotsWord_perm ha ss trail ht hlow, d.avoid_iff_marked.mpr hav, ?_⟩
  simpa only [show d.factors = slotsFactors cut ss from rfl, slotsFactors_length] using d.separated ha


end GilLopezWeiner
