/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/NestedPrefixAllocation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/NestedPrefixAllocation
   mirror-E: none(waiver:nested-prefix-supply-constructive)
   anchors: []
   utility: none
   digest: Exact constructive nested supply and demand theorem by cumulative interval overlap. -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.NestedPrefixAllocation
noncomputable section

private def cum (f : ℕ→ℚ) (k : ℕ) : ℚ := ∑ i∈Finset.range k,f i

private theorem cum_succ (f : ℕ→ℚ) (k : ℕ) : cum f (k+1)=cum f k+f k := by
  simp [cum,Finset.sum_range_succ]

private theorem cum_mono (f : ℕ→ℚ) (N : ℕ) (hf : ∀ i≤N,0≤f i)
    (a b : ℕ) (hab : a≤b) (hb : b≤N+1) : cum f a≤cum f b := by
  unfold cum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hab)
  intro i hi _
  exact hf i (by have hh:=Finset.mem_range.mp hi; omega)

private theorem cum_nonneg (f : ℕ→ℚ) (N : ℕ) (hf : ∀ i≤N,0≤f i)
    (a : ℕ) (ha : a≤N+1) : 0≤cum f a := by
  unfold cum
  apply Finset.sum_nonneg
  intro i hi
  exact hf i (by have hh:=Finset.mem_range.mp hi; omega)

private def inc (a b x : ℚ) : ℚ := min b x-min a x

private theorem inc_clamp (a b x : ℚ) (hab : a≤b) :
    inc a b x=min (b-a) (max 0 (x-a)) := by
  unfold inc
  by_cases hxa : x≤a
  · rw [min_eq_right (hxa.trans hab),min_eq_right hxa,max_eq_left (by linarith),
      min_eq_right (by linarith : 0≤b-a)]
    ring
  · have hax : a≤x := le_of_lt (lt_of_not_ge hxa)
    rw [min_eq_left hax,max_eq_right (by linarith)]
    by_cases hxb : x≤b
    · rw [min_eq_right hxb,min_eq_right (by linarith)]
    · have hbx : b≤x := le_of_lt (lt_of_not_ge hxb)
      rw [min_eq_left hbx,min_eq_left (by linarith)]

private theorem inc_mono (a b x y : ℚ) (hab : a≤b) (hxy : x≤y) :
    inc a b x ≤ inc a b y := by
  rw [inc_clamp a b x hab,inc_clamp a b y hab]
  exact min_le_min_left _ (max_le_max_left _ (sub_le_sub_right hxy _))

private theorem inc_nonneg (a b x : ℚ) (hab : a≤b) : 0 ≤ inc a b x := by
  unfold inc
  exact sub_nonneg.mpr (min_le_min_right x hab)

private theorem inc_le_width (a b x : ℚ) (hab : a≤b) : inc a b x≤b-a := by
  rw [inc_clamp a b x hab]
  exact min_le_left _ _

private theorem inc_eq_zero_of_le (a b x : ℚ) (hab : a≤b) (hx : x≤a) :
    inc a b x=0 := by
  simp [inc,min_eq_right hx,min_eq_right (hx.trans hab)]

private theorem inc_eq_width_of_ge (a b x : ℚ) (hab : a≤b) (hx : b≤x) :
    inc a b x=b-a := by
  simp [inc,min_eq_left hx,min_eq_left (hab.trans hx)]

/-- Cumulative interval overlap computed using only rational min.
The two forms telescope independently along rows and columns. -/
private def overlap (A B : ℕ→ℚ) (u s : ℕ) : ℚ :=
  inc (cum A u) (cum A (u+1)) (cum B (s+1))-
    inc (cum A u) (cum A (u+1)) (cum B s)

private theorem overlap_swap (A B : ℕ→ℚ) (u s : ℕ) :
    overlap A B u s=overlap B A s u := by
  unfold overlap inc
  rw [min_comm (cum A (u+1)) (cum B (s+1)),
    min_comm (cum A u) (cum B (s+1)),
    min_comm (cum A (u+1)) (cum B s),min_comm (cum A u) (cum B s)]
  ring

private theorem overlap_nonneg (A B : ℕ→ℚ) (N : ℕ)
    (hA : ∀ i≤N,0≤A i) (hB : ∀ i≤N,0≤B i)
    (u s : ℕ) (hu : u≤N) (hs : s≤N) : 0≤overlap A B u s := by
  unfold overlap
  apply sub_nonneg.mpr
  exact inc_mono _ _ _ _ (cum_mono A N hA u (u+1) (by omega) (by omega))
    (cum_mono B N hB s (s+1) (by omega) (by omega))

private theorem overlap_row (A B : ℕ→ℚ) (N : ℕ)
    (hA : ∀ i≤N,0≤A i) (u : ℕ) (hu : u≤N) :
    ∑ s∈Finset.range (N+1),overlap A B u s≤A u := by
  unfold overlap
  rw [Finset.sum_range_sub (f := fun i => inc (cum A u) (cum A (u+1)) (cum B i))]
  have ha := cum_nonneg A N hA u (by omega)
  have hab := cum_mono A N hA u (u+1) (by omega) (by omega)
  have hzero : cum B 0=0 := by simp [cum]
  rw [hzero,inc_eq_zero_of_le _ _ _ hab ha,sub_zero]
  have h:=inc_le_width (cum A u) (cum A (u+1)) (cum B (N+1)) hab
  rw [cum_succ] at h ⊢
  linarith

private theorem overlap_col (A B : ℕ→ℚ) (N : ℕ)
    (hB : ∀ i≤N,0≤B i) (hprefix : ∀ k≤N,cum B (k+1)≤cum A (k+1))
    (s : ℕ) (hs : s≤N) :
    ∑ u∈Finset.range (N+1),overlap A B u s=B s := by
  simp_rw [overlap_swap A B]
  unfold overlap
  rw [Finset.sum_range_sub (f := fun i => inc (cum B s) (cum B (s+1)) (cum A i))]
  have hb := cum_nonneg B N hB s (by omega)
  have hab := cum_mono B N hB s (s+1) (by omega) (by omega)
  have hzero : cum A 0=0 := by simp [cum]
  have htot : cum B (s+1)≤cum A (N+1) :=
    (cum_mono B N hB (s+1) (N+1) (by omega) (by omega)).trans (hprefix N le_rfl)
  rw [hzero,inc_eq_zero_of_le _ _ _ hab hb,sub_zero,
    inc_eq_width_of_ge _ _ _ hab htot,cum_succ]
  ring

private theorem overlap_forbidden (A B : ℕ→ℚ) (N : ℕ)
    (hA : ∀ i≤N,0≤A i) (hB : ∀ i≤N,0≤B i)
    (hprefix : ∀ k≤N,cum B (k+1)≤cum A (k+1))
    (u s : ℕ) (hu : u≤N) (hsu : s<u) :
    overlap A B u s=0 := by
  have hs : s≤N := by omega
  have hBmono := cum_mono B N hB s (s+1) (by omega) (by omega)
  have hAmono := cum_mono A N hA (s+1) u (by omega) (by omega)
  have hab := cum_mono A N hA u (u+1) (by omega) (by omega)
  have hcut : cum B (s+1)≤cum A u := (hprefix s hs).trans hAmono
  unfold overlap
  rw [inc_eq_zero_of_le _ _ _ hab hcut,
    inc_eq_zero_of_le _ _ _ hab (hBmono.trans hcut),sub_zero]

/-- Constructive finite prefix supply sufficiency. The actual allocation
is obtained by the intersections of consecutive cumulative supply
and demand intervals, with each unused residual routed to the final
(target-largest) column. This is a direct finite proof, not an assumed
flow or minimax theorem. -/
theorem nested_prefix_supply_suffices (N : ℕ) (A B : ℕ→ℚ)
    (hA : ∀ i≤N,0≤A i) (hB : ∀ i≤N,0≤B i)
    (hprefix : ∀ k≤N,(∑ i∈Finset.range (k+1),B i)≤∑ i∈Finset.range (k+1),A i) :
    ∃ x : ℕ→ℕ→ℚ,
      (∀ u≤N,∀ s≤N,0≤x u s) ∧
      (∀ u≤N,∀ s<u,x u s=0) ∧
      (∀ u≤N,∑ s∈Finset.range (N+1),x u s=A u) ∧
      (∀ s≤N,B s≤∑ u∈Finset.range (N+1),x u s) ∧
      (∀ s<N,∑ u∈Finset.range (N+1),x u s=B s) := by
  classical
  have hP : ∀ k≤N,cum B (k+1)≤cum A (k+1) := hprefix
  let rem (u : ℕ) : ℚ := A u-∑ s∈Finset.range (N+1),overlap A B u s
  let x (u s : ℕ) : ℚ := overlap A B u s+(if s=N then rem u else 0)
  have hrem (u : ℕ) (hu : u≤N) : 0≤rem u :=
    sub_nonneg.mpr (overlap_row A B N hA u hu)
  refine ⟨x,?_,?_,?_,?_,?_⟩
  · intro u hu s hs
    exact add_nonneg (overlap_nonneg A B N hA hB u s hu hs)
      (by split <;> first | exact hrem u hu | exact le_rfl)
  · intro u hu s hsu
    have hne : s≠N := by omega
    simp [x,hne,overlap_forbidden A B N hA hB hP u s hu hsu]
  · intro u hu
    have hs : (∑ s∈Finset.range (N+1),if s=N then rem u else 0)=rem u := by
      rw [Finset.sum_eq_single N]
      · simp
      · intro s _ hne
        simp [hne]
      · simp
    unfold x
    rw [Finset.sum_add_distrib,hs]
    dsimp [rem]
    ring
  · intro s hs
    have he : ∑ u∈Finset.range (N+1),overlap A B u s=B s :=
      overlap_col A B N hB hP s hs
    rw [←he]
    unfold x
    apply Finset.sum_le_sum
    intro u hu
    have hu' : u≤N := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hu
    have hh : 0≤(if s=N then rem u else 0) := by
      split
      · exact hrem u hu'
      · exact le_rfl
    linarith
  · intro s hs
    have hne : s≠N := by omega
    simp only [x,hne,if_false,add_zero]
    exact overlap_col A B N hB hP s (by omega)

#print axioms nested_prefix_supply_suffices
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.NestedPrefixAllocation
