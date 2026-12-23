/- GID: D5/S3/Combinatorics/GilLopezWeiner/RelabelSuffix
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transport of suffix decorations across the primitive alphabet shift. -/

import D5.S3.Combinatorics.GilLopezWeiner.DecorationExtraction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

/-- An increasing relabeling on the letters actually present preserves the
1324 test. Values outside the word can be mapped arbitrarily. -/
theorem has1324_map_iff {w : List ℕ} {g : ℕ → ℕ}
    (hg : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    Has1324 (w.map g) ↔ Has1324 w := by
  constructor
  · rintro ⟨a,b,c,d,hw,hac,hcb,hbd,had⟩
    obtain ⟨v,hv,he⟩ := List.sublist_map_iff.mp hw
    rcases v with _ | ⟨x, v⟩
    · simp at he
    rcases v with _ | ⟨y, v⟩
    · simp at he
    rcases v with _ | ⟨z, v⟩
    · simp at he
    rcases v with _ | ⟨t, v⟩
    · simp at he
    have ht : v = [] := by
      cases v with
      | nil => rfl
      | cons q qs => simp at he
    subst v
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := he
    exact ⟨x,y,z,t,hv,
      (hg x (hv.subset (by simp)) z (hv.subset (by simp))).mp hac,
      (hg z (hv.subset (by simp)) y (hv.subset (by simp))).mp hcb,
      (hg y (hv.subset (by simp)) t (hv.subset (by simp))).mp hbd,
      (hg x (hv.subset (by simp)) t (hv.subset (by simp))).mp had⟩
  · rintro ⟨a,b,c,d,hw,hac,hcb,hbd,had⟩
    have hm := hw.map g
    exact ⟨g a,g b,g c,g d,hm,
      (hg a (hw.subset (by simp)) c (hw.subset (by simp))).mpr hac,
      (hg c (hw.subset (by simp)) b (hw.subset (by simp))).mpr hcb,
      (hg b (hw.subset (by simp)) d (hw.subset (by simp))).mpr hbd,
      (hg a (hw.subset (by simp)) d (hw.subset (by simp))).mpr had⟩

/-- The same avoidance transfer also covers an empty retained tuple, whose
decorated singleton base has only the trailing low word. -/
theorem Decoration.avoid_iff_singleton {a n w}
    (d : Decoration a n w) (h : d.blocks.filter marked = []) :
    (¬ Has1324 w) ↔ (¬ Has1324 (a :: d.trail)) := by
  rw [d.avoid_iff_marked, h]
  change ¬ Has1324 d.trail ↔ ¬ Has1324 (a :: d.trail)
  constructor
  · intro ht
    rintro ⟨x,y,z,t,hw,hxz,hzy,hyt,hxt⟩
    rw [List.sublist_cons_iff] at hw
    rcases hw with hw | ⟨r, he, hw⟩
    · exact ht ⟨x,y,z,t,hw,hxz,hzy,hyt,hxt⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      have := d.validTrail t (hw.subset (by simp))
      omega
  · intro ht hpat
    exact ht (hpat.mono (List.Sublist.cons _ (List.Sublist.refl _)))


end GilLopezWeiner
