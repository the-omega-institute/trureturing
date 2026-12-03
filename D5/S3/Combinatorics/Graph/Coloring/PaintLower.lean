/- GID: D5/S3/Combinatorics/Graph/Coloring/PaintLower
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/PaintLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lister wins on the balanced bipartite join when k + 3 is at most m. -/

import D5.S3.Combinatorics.Graph.Coloring.PaintGame

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Coloring.PaintGame

variable {m k : ℕ}

private abbrev SVertex (m k : ℕ) := Vertex (sikoraParts m k)
private abbrev SPosition (m k : ℕ) := Position (sikoraParts m k)

private def lowerMark (s : SPosition m k) (U : Finset (Fin (k + 2))) (t : ℕ) :
    Finset (SVertex m k) :=
  s.remaining.filter fun v => ¬ (v.1 ∈ U ∧ v.1.val < 2 ∧ v.2.val = t)

/-- A vertex in each part that Lister marks whenever the part is untouched. -/
private def representative (h : k + 3 ≤ m) (i : Fin (k + 2)) : SVertex m k :=
  ⟨i, ⟨if i.val < 2 then k + 2 else 0, by
    unfold sikoraParts
    split
    · omega
    · decide⟩⟩

private theorem two_survivors {s : SPosition m k} {v w : SVertex m k}
    (hv : v ∈ s.remaining) (hw : w ∈ s.remaining) (hd : v.1 ≠ w.1)
    (htv : s.tokens v ≤ 1) (htw : s.tokens w ≤ 1) : ¬ Winning s := by
  intro hwin
  have hm : LegalMark s {v, w} := by
    constructor
    · simp
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact hw
  obtain ⟨P, hp, hn⟩ := (winning_iff s).mp hwin |>.2 _ hm
  have hs := (winning_iff _).mp hn |>.1
  have hpaintv : v ∈ P := by
    by_contra hnot
    have hpos := hs v (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
    simp [next] at hpos
    omega
  have hpaintw : w ∈ P := by
    by_contra hnot
    have hpos := hs w (Finset.mem_sdiff.mpr ⟨hw, hnot⟩)
    simp [next] at hpos
    omega
  exact hd (hp.2 v hpaintv w hpaintw)

set_option maxHeartbeats 1000000 in
/-- After `t` rounds, at least `k + 2 - t` parts are untouched. If this
bound is tight, each touched side has a survivor from its first omission. -/
private theorem lower_invariant (h : k + 3 ≤ m) (t : ℕ) (ht : t ≤ k + 2)
    (s : SPosition m k) (U : Finset (Fin (k + 2)))
    (hc : k + 2 - t ≤ U.card)
    (hu : ∀ v : SVertex m k, v.1 ∈ U →
      v ∈ s.remaining ∧ s.tokens v = k + 2 - t +
        (if v.1.val < 2 ∧ v.2.val < t then 1 else 0))
    (hs : U.card = k + 2 - t → ∀ i : Fin (k + 2), i.val < 2 → i ∉ U →
      ∃ v : SVertex m k, v.1 = i ∧ v ∈ s.remaining ∧ s.tokens v ≤ k + 2 - t + 1) :
    ¬ Winning s := by
  intro hw
  by_cases hlast : t = k + 2
  · have he : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      have hv := hu (representative h i) hi
      have hzero : ¬ ((representative h i).1.val < 2 ∧
          (representative h i).2.val < t) := by
        simp only [representative]
        split <;> simp_all
      have htoken : s.tokens (representative h i) = k + 2 - t := by
        simpa only [ite_eq_right hzero, Nat.add_zero] using hv.2
      exact not_winning_of_exhausted hv.1 (by omega) hw)
    have hcEq : U.card = k + 2 - t := by simp [he, hlast]
    let i : Fin (k + 2) := ⟨0, by omega⟩
    let j : Fin (k + 2) := ⟨1, by omega⟩
    have hiSide : i.val < 2 := by
      change 0 < 2
      decide
    have hjSide : j.val < 2 := by
      change 1 < 2
      decide
    obtain ⟨v, hv, hvr, hvt⟩ := hs hcEq i hiSide (by simp [he])
    obtain ⟨w, hw', hwr, hwt⟩ := hs hcEq j hjSide (by simp [he])
    apply two_survivors hvr hwr _ (by omega) (by omega) hw
    rw [hv, hw']
    intro hij
    have := congrArg Fin.val hij
    simp [i, j] at this
  · let M := lowerMark s U t
    have hrep : ∀ i ∈ U, representative h i ∈ M := by
      intro i hi
      have hv := (hu (representative h i) hi).1
      apply Finset.mem_filter.mpr
      refine ⟨hv, ?_⟩
      simp only [representative, hi, true_and]
      by_cases hside : i.val < 2
      · simp only [hside, ite_true, true_and]
        omega
      · simp [hside]
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hm : LegalMark s M := ⟨⟨representative h i, hrep i hi⟩, Finset.filter_subset _ _⟩
    obtain ⟨P, hp, hn⟩ := (winning_iff s).mp hw |>.2 M hm
    let chosen := P.image Sigma.fst
    let U' := U \ chosen
    have hchosen : chosen.card ≤ 1 := legalReply_parts_card hp
    have hdrop : U.card ≤ U'.card + 1 := by
      have hsplit : U'.card + (U ∩ chosen).card = U.card :=
        Finset.card_sdiff_add_card_inter U chosen
      have hinter : (U ∩ chosen).card ≤ chosen.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have hc' : k + 2 - (t + 1) ≤ U'.card := by omega
    have hstay : ∀ v : SVertex m k, v.1 ∉ chosen → v ∉ P :=
      fun _ hnmem hmem => hnmem (Finset.mem_image_of_mem _ hmem)
    apply lower_invariant h (t + 1) (by omega) (next s M P) U' hc' _ _ hn
    · intro v hv
      obtain ⟨hvu, hvchosen⟩ := Finset.mem_sdiff.mp hv
      have hvold := hu v hvu
      have hnot := hstay v hvchosen
      refine ⟨Finset.mem_sdiff.mpr ⟨hvold.1,hnot⟩, ?_⟩
      simp only [next, M, lowerMark, Finset.mem_filter, hvold.1, hvu, true_and]
      rw [hvold.2]
      by_cases hside : v.1.val < 2
      · by_cases heq : v.2.val = t
        · simp [hside, heq]
          omega
        · have hequiv : v.2.val < t + 1 ↔ v.2.val < t := by omega
          simp only [hside, heq, hequiv, true_and, not_false_eq_true, ite_true]
          split <;> omega
      · simp [hside]
        omega
    · intro hcEq l hside hl
      have hcOld : U.card = k + 2 - t := by omega
      obtain ⟨j, hju, hjchosen⟩ : ∃ j ∈ U, j ∈ chosen := by
        by_contra! hnone
        have he : U' = U := Finset.Subset.antisymm Finset.sdiff_subset
          (fun i hi => Finset.mem_sdiff.mpr ⟨hi, hnone i hi⟩)
        rw [he] at hcEq
        omega
      have honly : ∀ i ∈ chosen, i = j := fun i hi =>
        Finset.card_le_one.mp hchosen i hi j hjchosen
      by_cases hlj : l = j
      · subst l
        let v : SVertex m k := ⟨j, ⟨t, by simp [sikoraParts, hside]; omega⟩⟩
        have hv := hu v hju
        have hmark : v ∉ M := by
          simp only [M, lowerMark, Finset.mem_filter, v, hju, hside, true_and,
            not_true_eq_false, and_false, not_false_eq_true]
        have hnot : v ∉ P := fun hvp => hmark (hp.1 hvp)
        refine ⟨v, rfl, Finset.mem_sdiff.mpr ⟨hv.1, hnot⟩, ?_⟩
        have htok : s.tokens v = k + 2 - t := by simpa [v] using hv.2
        simp [next, hmark, htok]
        omega
      · have hlchosen : l ∉ chosen := fun hmem => hlj (honly l hmem)
        have hlu : l ∉ U := fun hmem => hl (Finset.mem_sdiff.mpr ⟨hmem, hlchosen⟩)
        obtain ⟨v, hv, hvr, htkn⟩ := hs hcOld l hside hlu
        have hmark : v ∈ M := by simp [M, lowerMark, hvr, hv, hlu]
        have hnot := hstay v (by simpa only [hv] using hlchosen)
        refine ⟨v, hv, Finset.mem_sdiff.mpr ⟨hvr, hnot⟩, ?_⟩
        simp [next, hmark]
        omega
termination_by k + 2 - t

/-- Lister defeats the uniform `k + 2` token assignment when `m ≥ k + 3`. -/
theorem sikora_not_paintable (m k : ℕ) (h : k + 3 ≤ m) : ¬ SikoraPaintable m k := by
  apply lower_invariant h 0 (by omega) (initial (sikoraParts m k) (k + 2)) Finset.univ
  · simp
  · simp [initial]
  · simp

end D5.S3.Combinatorics.Graph.Coloring.PaintGame
