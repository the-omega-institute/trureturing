/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaChunks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Split the finite cover check into list intervals. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaIntegrated

namespace MostafaLeaf

def coverSlice (k start count : ℕ) : Bool :=
  (((cover k).drop start).take count).all fastCheckCode

theorem all_take_drop {α : Type*} (p : α → Bool) (xs : List α) (n : ℕ) :
    ((xs.take n).all p && (xs.drop n).all p) = xs.all p := by
  rw [← List.all_append, List.take_append_drop]

theorem coverSlice_mem {k start count : ℕ} (h : coverSlice k start count = true)
    (i : ℕ) (hc : i < (cover k).length) (hs : start ≤ i) (he : i < start + count) :
    fastCheckCode ((cover k)[i]'hc) = true := by
  apply List.all_eq_true.mp h
  have hi : i - start < ((cover k).drop start).length := by
    rw [List.length_drop]
    omega
  have ht : i - start < (((cover k).drop start).take count).length := by
    rw [List.length_take]
    omega
  have hm := List.getElem_mem (l := ((cover k).drop start).take count) (n := i - start) ht
  simpa only [List.getElem_take, List.getElem_drop,
    show start + (i - start) = i by omega] using hm

/-- Any certified intervals that cover every index suffice, with no assumptions on overlap. -/
theorem fastCoverCheck_of_slices
    (h : ∀ (k : Fin 7) (i : ℕ), i < (cover k.val).length →
      ∃ start count, start ≤ i ∧ i < start + count ∧ coverSlice k.val start count = true) :
    fastCoverCheck = true := by
  apply List.all_eq_true.mpr
  intro k _
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨start, count, hs, he, hcert⟩ := h k i hi
  exact coverSlice_mem hcert i hi hs he

/-- Fixed-width chunks can be assembled from exactly the required block indices. -/
theorem coverAll_of_chunks {k width : ℕ} (hw : 0 < width)
    (h : ∀ j, j * width < (cover k).length → coverSlice k (j * width) width = true) :
    (cover k).all fastCheckCode = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hs := Nat.div_mul_le_self i width
  have he : i < (i / width) * width + width := by
    have hdiv := Nat.mod_add_div i width
    have hmod := Nat.mod_lt i hw
    rw [Nat.mul_comm width] at hdiv
    omega
  exact coverSlice_mem (h (i / width) (hs.trans_lt hi)) i hi hs he

end MostafaLeaf
