/- GID: D5/S3/Combinatorics/GilLopezWeiner/SuffixBridge
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Suffix order and the bound on marked factors. -/

import D5.S3.Combinatorics.GilLopezWeiner.MarkedCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix
open D5.S3.Combinatorics.Permutation.ClassicalPattern213 (Has213)

private theorem has1324_iff {w : List ℕ} : Has1324 w ↔ ¬ Avoids1324 w := by
  constructor
  · rintro ⟨a, b, c, d, h, hac, hcb, hbd, _⟩ havoid
    exact havoid hac hcb hbd h
  · intro h
    by_contra hn
    apply h
    intro a b c d hac hcb hbd hw
    exact hn ⟨a, b, c, d, hw, hac, hcb, hbd, by omega⟩

private theorem sublist_right_of_head_notMem {u v xs : List ℕ} {x : ℕ}
    (h : (x :: xs).Sublist (u ++ v)) (hx : x ∉ u) : (x :: xs).Sublist v := by
  obtain ⟨l, r, hlr, hlu, hrv⟩ := List.sublist_append_iff.mp h
  cases l with
  | nil => exact (List.nil_append r ▸ hlr) ▸ hrv
  | cons y ys =>
    have hxy : x = y := (List.cons.inj hlr).1
    exact (hx (hxy ▸ hlu.subset (by simp))).elim

/-- A pattern using an inserted letter starts in the decorated suffix.
An all-old occurrence would already lie in the base permutation. -/
theorem avoid_whole_iff_suffix {cut : ℕ} {pre suf : List ℕ}
    (hpre : ∀ x ∈ pre, cut ≤ x)
    (hbase : ¬ Has1324 (pre ++ oldOnly cut suf)) :
    (¬ Has1324 (pre ++ suf)) ↔ (¬ Has1324 suf) := by
  constructor
  · intro h hp
    exact h (hp.mono (List.sublist_append_right _ _))
  · intro hsuf h
    obtain ⟨a, b, c, d, hw, hac, hcb, hbd, had⟩ := h
    by_cases ha : a < cut
    · have hn : a ∉ pre := fun hmem => (Nat.not_lt_of_ge (hpre a hmem)) ha
      exact hsuf ⟨a,b,c,d,sublist_right_of_head_notMem hw hn,hac,hcb,hbd,had⟩
    · have hall : cut ≤ a ∧ cut ≤ b ∧ cut ≤ c ∧ cut ≤ d := by omega
      have hf := hw.filter (fun x => decide (cut ≤ x))
      have hpre' : pre.filter (fun x => decide (cut ≤ x)) = pre := by
        apply List.filter_eq_self.mpr
        simpa using hpre
      rw [List.filter_append, hpre'] at hf
      have hpat : [a,b,c,d].filter (fun x => decide (cut ≤ x)) = [a,b,c,d] := by
        simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
      rw [hpat] at hf
      exact hbase ⟨a,b,c,d,hf,hac,hcb,hbd,had⟩

private theorem frame_bounds {p : Frame} (hp : p.Valid) {x : ℕ} (hx : x ∈ p.word) :
    p.lo ≤ x := by
  obtain ⟨i, _, hi⟩ := List.mem_range'.mp (hp.2.1.mem_iff.mp hx)
  omega

private theorem frame_suffix_gt {p : Frame} (hp : p.Valid) {x : ℕ} (hx : x ∈ p.suffix) :
    p.lo < x := by
  have hlo := frame_bounds hp (show x ∈ p.word by simp [Frame.word, hx])
  have hnd := hp.2.1.nodup_iff.mpr List.nodup_range'
  have hne : p.lo ≠ x := by
    intro h
    subst x
    simp only [Frame.word, List.nodup_append, List.nodup_cons, List.mem_append,
      List.mem_cons, not_or] at hnd
    exact hnd.2.1.1.2.2 hx
  omega

theorem frame_suffix_avoids213 {p : Frame} (hp : p.Valid) : ¬ Has213 p.suffix := by
  rintro ⟨b,c,d,hw,hcb,hbd⟩
  have hc := frame_suffix_gt hp (hw.subset (by simp : c ∈ [b,c,d]))
  apply hp.2.2 hc hcb hbd
  unfold Frame.word
  apply List.sublist_append_of_sublist_right
  apply List.Sublist.cons_cons
  exact List.sublist_append_of_sublist_right (hw.cons _)

theorem Decoration.baseSuffix {a n w} (d : Decoration a n w) :
    oldSuffix d.blocks = (Frame.compose d.factors).suffix := by
  rw [oldSuffix_eq, d.blockAlignment, compose_suffix]

private theorem desc_of_alignment {bs : List Block} {ss : List (List ℕ)}
    (heq : bs.map blockValues = ss)
    (hd : ss.Pairwise (fun u v => ∀ x ∈ u, ∀ y ∈ v, y < x)) :
    bs.Pairwise Desc := by
  rw [← heq, List.pairwise_map] at hd
  apply hd.imp
  intro b c h p hp q hq
  exact h p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩) q.2 (List.mem_map.mpr ⟨q,hq,rfl⟩)

/-- The marked decorated suffix carries exactly the avoidance test for the
whole permutation. The prefix is accounted for by base avoidance. -/
theorem Decoration.avoid_iff_marked {a n w} (d : Decoration a n w) :
    (¬ Has1324 w) ↔
      (¬ Has1324 (word (d.blocks.filter marked) ++ d.trail)) := by
  obtain ⟨hv, hlo, _, _⟩ := compose_valid d.validFactors d.nonempty
  have hp : ∀ x ∈ framePrefix (Frame.compose d.factors), a ≤ x := by
    intro x hx
    rw [← hlo]
    apply frame_bounds hv
    rw [frame_word]
    exact List.mem_append_left _ hx
  have hold : oldOnly a (word d.blocks ++ d.trail) = (Frame.compose d.factors).suffix := by
    change (List.filter _ (word d.blocks ++ d.trail)) = _
    rw [List.filter_append]
    change oldOnly a (word d.blocks) ++ oldOnly a d.trail = _
    rw [oldOnly_word d.validBlocks, low_word_oldOnly_nil d.validTrail, List.append_nil, d.baseSuffix]
  have hbase : ¬ Has1324
      (framePrefix (Frame.compose d.factors) ++ oldOnly a (word d.blocks ++ d.trail)) := by
    rw [hold, ← frame_word]
    exact fun h => has1324_iff.mp h hv.2.2
  conv_lhs => rw [d.rendered, avoid_whole_iff_suffix hp hbase]
  apply (marked_suffix_deletion a d.blocks d.trail d.validBlocks
    (desc_of_alignment d.blockAlignment (suffix_blocks_decreasing d.validFactors))
    d.validTrail _).symm
  rw [d.baseSuffix]
  exact frame_suffix_avoids213 hv


end GilLopezWeiner
