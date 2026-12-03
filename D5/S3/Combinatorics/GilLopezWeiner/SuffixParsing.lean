/- GID: D5/S3/Combinatorics/GilLopezWeiner/SuffixParsing
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parsing small-letter runs before old suffix entries. -/

import D5.S3.Combinatorics.GilLopezWeiner.SuffixBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

/-- The list of attached words, with the final low word kept separately. -/
def parseSuffix (cut : ℕ) : List ℕ → Block × List ℕ
  | [] => ([], [])
  | x :: xs =>
    let (b, tail) := parseSuffix cut xs
    if cut ≤ x then (([], x) :: b, tail)
    else match b with
      | [] => ([], x :: tail)
      | (u, y) :: bs => ((x :: u, y) :: bs, tail)

theorem parseSuffix_spec (cut : ℕ) (w : List ℕ) :
    let (b, tail) := parseSuffix cut w
    Valid cut b ∧ (∀ x ∈ tail, x < cut) ∧ render b ++ tail = w := by
  induction w with
  | nil => simp [parseSuffix, Valid, render]
  | cons x xs ih =>
    cases he : parseSuffix cut xs with
    | mk b tail =>
      rw [he] at ih
      obtain ⟨hb, ht, hr⟩ := ih
      by_cases hx : cut ≤ x
      · simp only [parseSuffix, he, hx, ite_true]
        refine ⟨?_, ht, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · simp [hx]
          · exact hb p hp
        · simpa only [render, List.flatMap_cons, List.nil_append, List.singleton_append,
            List.cons_append, List.append_assoc] using congrArg (List.cons x) hr
      · cases b with
        | nil =>
          simp only [parseSuffix, he, hx, ite_false]
          have htail : tail = xs := by simpa [render] using hr
          exact ⟨hb, by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · omega
            · exact ht y hy, by simpa [render] using congrArg (List.cons x) htail⟩
        | cons p bs =>
          obtain ⟨u, y⟩ := p
          simp only [parseSuffix, he, hx, ite_false]
          refine ⟨?_, ht, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · obtain ⟨hy, hu⟩ := hb (u,y) (by simp)
              refine ⟨hy, ?_⟩
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · omega
              · exact hu z hz
            · exact hb p (List.mem_cons_of_mem _ hp)
          · simpa only [render, List.flatMap_cons, List.cons_append, List.append_assoc]
              using congrArg (List.cons x) hr

private theorem parseSuffix_all_low {cut : ℕ} {w : List ℕ}
    (h : ∀ x ∈ w, x < cut) : parseSuffix cut w = ([], w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have he := ih fun y hy => h y (by simp [hy])
    simp [parseSuffix, he, Nat.not_le.mpr hx]

private theorem parseSuffix_prepend_low {cut y : ℕ} {u v tail : List ℕ} {b : Block}
    (hu : ∀ x ∈ u, x < cut) (hparse : parseSuffix cut v = (([], y) :: b, tail)) :
    parseSuffix cut (u ++ v) = ((u, y) :: b, tail) := by
  induction u with
  | nil => exact hparse
  | cons x xs ih =>
    have hx := hu x (by simp)
    have he := ih (fun z hz => hu z (by simp [hz]))
    simp [parseSuffix, he, Nat.not_le.mpr hx]

theorem parseSuffix_render {cut : ℕ} {b : Block} {tail : List ℕ}
    (hb : Valid cut b) (ht : ∀ x ∈ tail, x < cut) :
    parseSuffix cut (render b ++ tail) = (b, tail) := by
  induction b with
  | nil => exact parseSuffix_all_low ht
  | cons p bs ih =>
    obtain ⟨u, y⟩ := p
    obtain ⟨hy, hu⟩ := hb (u,y) (by simp)
    have he := ih fun p hp => hb p (List.mem_cons_of_mem _ hp)
    change parseSuffix cut ((u ++ [y]) ++ render bs ++ tail) = _
    rw [List.append_assoc, List.append_assoc]
    apply parseSuffix_prepend_low hu
    change parseSuffix cut (y :: (render bs ++ tail)) = _
    simp [parseSuffix, he, hy]

/-- The per-entry words and final word are uniquely recoverable. -/
theorem suffix_attachments_unique {cut : ℕ} {b c : Block} {u v : List ℕ}
    (hb : Valid cut b) (hc : Valid cut c)
    (hu : ∀ x ∈ u, x < cut) (hv : ∀ x ∈ v, x < cut)
    (he : render b ++ u = render c ++ v) : b = c ∧ u = v := by
  have hparse := congrArg (parseSuffix cut) he
  rw [parseSuffix_render hb hu, parseSuffix_render hc hv] at hparse
  exact Prod.mk.inj hparse


end GilLopezWeiner
