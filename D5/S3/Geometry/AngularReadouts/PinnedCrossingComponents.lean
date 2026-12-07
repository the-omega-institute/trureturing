/- GID: D5/S3/Geometry/AngularReadouts/PinnedCrossingComponents
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PinnedCrossingComponents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit family with k distinct active starts at the middle has at most one free closed-window component at every cut. -/
import D5.S3.Geometry.AngularReadouts.ComponentWindowCircuit

namespace D5.S3.Geometry.AngularReadouts.PinnedCrossingComponents
open IntervalTape ActiveWindowStarts ComponentWindowSweep ClosedWindowComponents
set_option autoImplicit false

private def pin (j : ℕ) : Window := ⟨0,j,0⟩
private def long (k j : ℕ) : Window := ⟨j,k+j+1,0⟩
def windows (k : ℕ) := (List.range k).map pin ++ (List.range k).map (long k)

theorem fits (k : ℕ) (w : Window) (hw : w ∈ windows k) : Fits (2*k) w := by
  simp only [windows,List.mem_append,List.mem_map,List.mem_range] at hw
  rcases hw with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;> simp [pin,long,Fits] <;> omega

theorem middle (k : ℕ) : starts (windows k) k=Finset.range k := by
  ext a
  simp only [starts,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq,Finset.mem_range]
  constructor
  · rintro ⟨w,⟨_,h,_⟩,rfl⟩
    exact h
  · intro ha
    exact ⟨long k a,⟨List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩),
      ha,by simp [long]⟩,rfl⟩

private theorem tied (k t a : ℕ) (ha : a ∈ starts (windows k) t) :
    Connected t (windows k) 0 a := by
  obtain ⟨w,⟨hw,ht⟩,rfl⟩ : ∃ w, (w ∈ windows k ∧ w.first<t ∧ t<w.last) ∧ w.first=a := by
    simpa [starts] using ha
  simp only [windows,List.mem_append,List.mem_map,List.mem_range] at hw
  rcases hw with ⟨j,_,rfl⟩|⟨j,hj,rfl⟩
  · exact .refl _
  · by_cases eq : j=0
    · subst j; exact .refl _
    · refine .rel _ _ ⟨pin j,List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩),?_,rfl,rfl⟩
      have lt : j<t := ht.1
      simp [closed,pin,Nat.pos_of_ne_zero eq,lt.le]

theorem bound (k t : ℕ) : (roots (windows k) t).card ≤ 1 := by
  have sub : roots (windows k) t ⊆ {(labels t (windows k) 0).1} := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hr).2
    exact Finset.mem_singleton.mpr ((connected_iff ..).mp (tied k t a ha)).symm
  simpa using Finset.card_le_card sub

theorem circuit_size (k : ℕ) : ComponentWindowCircuit.gateCount (2*k) (windows k) ≤ 36864*(2*k) :=
  ComponentWindowCircuit.size (2*k) 1 (windows k) (fun i => bound k i.val) |>.trans_eq (by ring)

end D5.S3.Geometry.AngularReadouts.PinnedCrossingComponents
