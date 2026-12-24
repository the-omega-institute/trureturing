/- GID: D5/S3/Combinatorics/Polycubes/MembershipParityFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/MembershipParityFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact score compression and parity rounding for rectangular fill probes. -/
import D5.S3.Combinatorics.Polycubes.OrderedFillProbe
import D5.S3.Combinatorics.Polycubes.ParityScoreRounding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Tuple.Sort

/-! Omega original. Compress the aligned rectangular parity grid by feasible-set membership. -/

set_option autoImplicit false

open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

open Finset

namespace D5.S3.Combinatorics.Polycubes.MembershipParityFill

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mask (M : Finset (Finset ι)) (i : ι) : Finset (Finset ι) :=
  M.filter (fun S => i ∈ S)

/-- Occupied membership patterns of the numbered axes. -/
def groups (M : Finset (Finset ι)) : Finset (Finset (Finset ι)) :=
  univ.image (mask M)

private def axesAt (M : Finset (Finset ι)) (W : Finset (Finset ι)) : Finset ι :=
  univ.filter (fun i => mask M i = W)

private theorem score_by_membership (M : Finset (Finset ι)) (S : Finset ι) (hS : S ∈ M)
    (y : ι → ℤ) :
    (∑ i, (if i ∈ S then 1 else -1) * y i) =
      ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * (∑ i ∈ axesAt M W, y i) := by
  let c (W : Finset (Finset ι)) : ℤ := if S ∈ W then 1 else -1
  have hMaps : ∀ i ∈ (univ : Finset ι), mask M i ∈ groups M :=
    fun i _ => mem_image_of_mem _ (mem_univ i)
  calc
    _ = ∑ i, c (mask M i) * y i := by
      apply sum_congr rfl
      intro i _
      simp [c, mask, hS]
    _ = ∑ W ∈ groups M, ∑ i ∈ axesAt M W, c (mask M i) * y i := by
      symm
      exact sum_fiberwise_of_maps_to hMaps _
    _ = _ := by
      apply sum_congr rfl
      intro W _
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]

private theorem sum_labels (n h z : ℕ) (hz : z ≤ n*h) :
    ∃ t : Fin n → Fin (h+1), ∑ i, (t i).val = z := by
  induction n generalizing z with
  | zero =>
      have hzero : z = 0 := by simpa using hz
      exact ⟨fun i => i.elim0, by simp [hzero]⟩
  | succ n ih =>
      let a := min z h
      have ha := min_le_right z h
      have hrest : z - a ≤ n*h := by
        rw [Nat.succ_mul] at hz
        dsimp [a]
        omega
      obtain ⟨t, ht⟩ := ih _ hrest
      refine ⟨Fin.cons ⟨a, Nat.lt_succ_of_le ha⟩ t, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ht]
      have := min_le_left z h
      omega

private theorem realize_group_labels (M : Finset (Finset ι)) (h : ℕ)
    (z : Finset (Finset ι) → ℕ) (hz : ∀ W ∈ groups M, z W ≤ (axesAt M W).card*h) :
    ∃ t : ι → Fin (h+1), ∀ W ∈ groups M, ∑ i ∈ axesAt M W, (t i).val = z W := by
  classical
  have per_group (W : Finset (Finset ι)) :
      ∃ t : ι → Fin (h+1), W ∈ groups M → ∑ i ∈ axesAt M W, (t i).val = z W := by
    by_cases hW : W ∈ groups M
    · obtain ⟨l, hl⟩ := sum_labels (axesAt M W).card h (z W) (hz W hW)
      let t (i : ι) : Fin (h+1) :=
        if hi : i ∈ axesAt M W then l ((axesAt M W).equivFin ⟨i, hi⟩) else 0
      refine ⟨t, fun _ => ?_⟩
      rw [← sum_coe_sort (axesAt M W), ← (axesAt M W).equivFin.symm.sum_comp, ← hl]
      apply sum_congr rfl
      intro j _
      simp [t]
    · exact ⟨fun _ => 0, fun h => (hW h).elim⟩
  choose t ht using per_group
  refine ⟨fun i => t (mask M i) i, fun W hW => ?_⟩
  rw [← ht W hW]
  apply sum_congr rfl
  intro i hi
  change (t (mask M i) i).val = (t W i).val
  rw [(mem_filter.mp hi).2]

end D5.S3.Combinatorics.Polycubes.MembershipParityFill


namespace D5.S3.Combinatorics.Polycubes.MembershipParityFill

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def label {r : ℕ} (j : Fin (r/2+1)) : ℤ := (r % 2 : ℕ) + 2 * (j.val : ℤ)

/-- Minimum aggregate of aligned nonnegative radius-grid coordinates in a pattern. -/
def low (M : Finset (Finset ι)) (r : ℕ) (W : Finset (Finset ι)) : ℤ :=
  (axesAt M W).card * (r % 2 : ℕ)

/-- Maximum aggregate of aligned nonnegative radius-grid coordinates in a pattern. -/
def high (M : Finset (Finset ι)) (r : ℕ) (W : Finset (Finset ι)) : ℤ :=
  (axesAt M W).card * (r : ℤ)

private def aggregate (M : Finset (Finset ι)) {r : ℕ} (t : ι → Fin (r/2+1))
    (W : Finset (Finset ι)) : ℤ := ∑ i ∈ axesAt M W, label (t i)

private theorem span (n r : ℕ) :
    (n : ℤ) * (r : ℤ) = n * (r % 2 : ℕ) + 2 * (n * (r / 2) : ℕ) := by
  simp only [Nat.cast_mul]
  have hr : (r : ℤ) = ((r % 2 : ℕ) : ℤ) + 2 * ((r/2 : ℕ) : ℤ) := by omega
  linear_combination (n : ℤ)*hr

private theorem aggregate_readout
    (M : Finset (Finset ι)) (r : ℕ) (t : ι → Fin (r/2+1))
    (W : Finset (Finset ι)) :
    aggregate M t W = low M r W + 2 * ((∑ i ∈ axesAt M W, (t i).val : ℕ) : ℤ) := by
  unfold aggregate label low
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  push_cast
  rw [mul_sum]

private theorem grid_aggregate_iff (M : Finset (Finset ι)) (r : ℕ) (y : Finset (Finset ι) → ℤ) :
    (∃ t, ∀ W ∈ groups M, aggregate M (r := r) t W = y W) ↔
      ∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W ∧
        (y W - low M r W) % 2 = 0 := by
  constructor
  · rintro ⟨t, ht⟩ W hW
    rw [← ht W hW, aggregate_readout]
    have hs : (∑ i ∈ axesAt M W, (t i).val) ≤ (axesAt M W).card * (r/2) := by
      exact (sum_le_sum fun i _ => Nat.le_of_lt_succ (t i).isLt).trans_eq (by simp)
    have hspan : high M r W = low M r W + 2 * (((axesAt M W).card * (r/2) : ℕ) : ℤ) :=
      span (axesAt M W).card r
    rw [hspan]
    omega
  · intro h
    let z (W : Finset (Finset ι)) := ((y W - low M r W)/2).toNat
    have hz : ∀ W ∈ groups M, z W ≤ (axesAt M W).card * (r/2) := by
      intro W hW
      obtain ⟨hlo, hhi, hpar⟩ := h W hW
      have hspan : high M r W = low M r W + 2 * (((axesAt M W).card * (r/2) : ℕ) : ℤ) :=
        span (axesAt M W).card r
      rw [hspan] at hhi
      dsimp [z]
      omega
    obtain ⟨t, ht⟩ := realize_group_labels M (r/2) z hz
    refine ⟨t, fun W hW => ?_⟩
    rw [aggregate_readout, ht W hW]
    obtain ⟨hlo, _, hpar⟩ := h W hW
    dsimp [z]
    omega

end D5.S3.Combinatorics.Polycubes.MembershipParityFill


namespace D5.S3.Combinatorics.Polycubes.MembershipParityFill

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem score_mono (S T : Finset ι) (hST : S ⊆ T) (y : ι → ℤ)
    (hy : ∀ i, 0 ≤ y i) :
    (∑ i, (if i ∈ S then 1 else -1) * y i) ≤
      (∑ i, (if i ∈ T then 1 else -1) * y i) := by
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, hST hi]
  · by_cases hj : i ∈ T
    · simp only [ite_eq_right hi, ite_eq_left hj, neg_mul, one_mul]
      have := hy i
      omega
    · simp [hi,hj]

private theorem all_rows_reduced (F M : Finset (Finset ι)) (hMF : M ⊆ F)
    (hgen : ∀ S ∈ F, ∃ T ∈ M, T ⊆ S)
    (r : ℕ) (t : ι → Fin (r/2+1)) (v : ℤ) :
    (∀ S ∈ F, v ≤ ∑ i, (if i ∈ S then 1 else -1) * label (t i)) ↔
      ∀ S ∈ M, v ≤ ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * aggregate M t W := by
  constructor
  · intro h S hS
    unfold aggregate
    rw [← score_by_membership M S hS (fun i => label (t i))]
    exact h S (hMF hS)
  · intro h S hS
    obtain ⟨T,hT,hTS⟩ := hgen S hS
    have hr := h T hT
    unfold aggregate at hr
    rw [← score_by_membership M T hT (fun i => label (t i))] at hr
    refine hr.trans (score_mono T S hTS _ fun i => ?_)
    unfold label
    omega

private theorem compressed_feasible_scores (F M : Finset (Finset ι)) (hMF : M ⊆ F)
    (hgen : ∀ S ∈ F, ∃ T ∈ M, T ⊆ S) (r : ℕ) (v : ℤ) :
    (∃ t : ι → Fin (r/2+1), ∀ S ∈ F,
      v ≤ ∑ i, (if i ∈ S then 1 else -1) * label (t i)) ↔
    ∃ y : Finset (Finset ι) → ℤ,
      (∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W ∧
        (y W - low M r W) % 2 = 0) ∧
      (∀ S ∈ M, v ≤ ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * y W) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨aggregate M t, (grid_aggregate_iff M r _).1 ⟨t, fun _ _ => rfl⟩, ?_⟩
    exact (all_rows_reduced F M hMF hgen r t v).1 ht
  · rintro ⟨y, hy, hscore⟩
    obtain ⟨t, ht⟩ := (grid_aggregate_iff M r y).2 hy
    refine ⟨t, (all_rows_reduced F M hMF hgen r t v).2 ?_⟩
    intro S hS
    have he : (∑ W ∈ groups M, (if S ∈ W then 1 else -1) * aggregate M t W) =
        ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * y W :=
      sum_congr rfl fun W hW => by rw [ht W hW]
    rw [he]
    exact hscore S hS

end D5.S3.Combinatorics.Polycubes.MembershipParityFill


namespace D5.S3.Combinatorics.Polycubes.MembershipParityFill

open Finset
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

/-- The axes with positive sign in a numbered sign vector. -/
def posSet {k : ℕ} (s : Fin k → ℤ) : Finset (Fin k) :=
  univ.filter (fun i => s i = 1)

private def toSign {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : ℤ :=
  if i ∈ S then 1 else -1

private theorem toSign_posSet {k : ℕ} (s : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    toSign (posSet s) = s := by
  funext i
  rcases hs i with hi|hi <;> simp [toSign, posSet, hi]

private theorem positiveGridIndex {r : ℕ} (t : Fin (r/2+1)) :
    ∃ j : Fin (r+1), centered j = label (r := r) t := by
  have ht := t.isLt
  refine ⟨⟨r/2+r%2+t.val, by omega⟩, ?_⟩
  unfold centered label
  norm_num [Nat.cast_add, Nat.cast_sub]
  omega

private theorem positiveGridLabel {r : ℕ} (j : Fin (r+1)) (h : 0 ≤ centered j) :
    ∃ t : Fin (r/2+1), label (r := r) t = centered j := by
  have hj := j.isLt
  unfold centered at h
  refine ⟨⟨j.val-(r/2+r%2), by omega⟩, ?_⟩
  change ((r % 2 : ℕ) : ℤ) + 2 * ((j.val - (r/2+r%2) : ℕ) : ℤ) =
    2 * (j.val : ℤ) - r
  omega

/-- An original full-grid score exceeds a given lower bound exactly when the
occupied patterns admit one common family of parity aggregates satisfying all
generator rows. -/
theorem compressed_rectangle_scores {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (hS : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (v : ℤ) :
    let T := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := T.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    (v ≤ gridLevel (signFamily L R D) hS r ↔
      ∃ y : Finset (Finset (Fin k)) → ℤ,
        (∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W ∧
          (y W-low M r W) % 2 = 0) ∧
        (∀ S ∈ M, v ≤ ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * y W)) := by
  classical
  intro T F hMF hgen
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := hS
    exact ⟨alignedSigns e s, alignedSigns_mem e hs⟩
  rw [← compressed_feasible_scores F M hMF hgen r v]
  have coordinates (t : Axis L R → Fin (r+1)) (x : Fin k → Fin (r/2+1))
      (hx : ∀ i, label (r := r) (x i) = alignedCoordinate t (e i)) (s : Fin k → ℤ)
      (hs : s ∈ T) :
      probeDot (alignProbe e t) s = ∑ i, toSign (posSet s) i * label (r := r) (x i) := by
    have hsign := (mem_thresholdSigns _ _ _).mp hs
    rw [toSign_posSet s hsign.1]
    unfold probeDot
    apply sum_congr rfl
    intro i _
    change s i * centered (alignProbe e t i) = _
    rw [hx]
    exact congrArg (fun z => s i * z) (centered_alignIndex _ _)
  constructor
  · intro hlevel
    let sort := Tuple.sort (marginGap L R ∘ e)
    have hsort : Monotone (marginGap L R ∘ (sort.trans e)) := Tuple.monotone_sort (marginGap L R ∘ e)
    obtain ⟨t,hn,_,hopt,_⟩ := ordered_fill_probe (sort.trans e) hsort D r hS hk
    have hlabel (i : Fin k) :
        ∃ x : Fin (r/2+1), label (r := r) x = alignedCoordinate t (e i) :=
      by
        have hc : centered (alignProbe e t i) = alignedCoordinate t (e i) :=
          centered_alignIndex _ _
        rw [← hc]
        exact positiveGridLabel _ (hc.symm ▸ hn _)
    choose x hx using hlabel
    refine ⟨x, fun S hSF => ?_⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hSF
    have hv : v ≤ probeMin T hT (alignProbe e t) := by rwa [← min_aligned e D hS hT, hopt]
    exact (hv.trans (probeMin_le_dot T hT _ hs)).trans_eq (coordinates t x hx s hs)
  · rintro ⟨x,hx⟩
    choose j hj using fun i => positiveGridIndex (x i)
    let t : Axis L R → Fin (r+1) := fun i => alignIndex i (j (e.symm i))
    have ht (i : Fin k) : label (r := r) (x i) = alignedCoordinate t (e i) := by
      unfold alignedCoordinate
      rw [← centered_alignIndex]
      change _ = centered (alignIndex _ (alignIndex _ _))
      rw [alignIndex_twice]
      simpa only [Equiv.symm_apply_apply] using (hj i).symm
    have hmin : v ≤ probeMin (signFamily L R D) hS t := by
      rw [min_aligned e D hS hT]
      apply le_min'
      intro u hu
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
      rw [coordinates t x ht s hs]
      exact hx (posSet s) (mem_image_of_mem _ hs)
    exact hmin.trans (le_max' _ _ (mem_image_of_mem _ (mem_univ t)))

end D5.S3.Combinatorics.Polycubes.MembershipParityFill


namespace D5.S3.Combinatorics.Polycubes.MembershipParityFill

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Occupied patterns in which the generator signs are not unanimous. -/
def mixed (M : Finset (Finset ι)) : Finset (Finset (Finset ι)) :=
  (groups M).filter (fun W => W.Nonempty ∧ W ≠ M)

/-- Signed coefficient of a membership pattern in a generator row. -/
def coefficient (S : Finset ι) (W : Finset (Finset ι)) : ℤ :=
  if S ∈ W then 1 else -1

/-- Favorable aggregate endpoint on a unanimous pattern. -/
def fixedValue (M : Finset (Finset ι)) (r : ℕ) (W : Finset (Finset ι)) : ℤ :=
  if W = M then high M r W else low M r W

private lemma mixed_subset (M : Finset (Finset ι)) : mixed M ⊆ groups M := filter_subset _ _

private lemma groups_subset (M : Finset (Finset ι)) {W : Finset (Finset ι)} (hW : W ∈ groups M) :
    W ⊆ M := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hW
  exact filter_subset _ _

private lemma fixed_mono (M : Finset (Finset ι)) (r : ℕ) (S : Finset ι) (hS : S ∈ M)
    (y : Finset (Finset ι) → ℤ)
    (hy : ∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W) :
    (∑ W ∈ groups M, coefficient S W * y W) ≤
      (∑ W ∈ mixed M, coefficient S W * y W) +
        ∑ W ∈ groups M \ mixed M, coefficient S W * fixedValue M r W := by
  rw [← sum_sdiff (mixed_subset M) (f := fun W => coefficient S W * y W)]
  rw [add_comm (∑ W ∈ mixed M, coefficient S W * y W)]
  apply add_le_add_left
  apply sum_le_sum
  intro W hW
  obtain ⟨hi, hmixed⟩ := mem_sdiff.mp hW
  by_cases hWM : W = M
  · subst W
    simpa [fixedValue, coefficient, hS] using (hy M hi).2
  · have hW0 : W = ∅ := by
      by_contra hh
      exact hmixed (mem_filter.mpr ⟨hi, nonempty_iff_ne_empty.mpr hh, hWM⟩)
    rw [show fixedValue M r W = low M r W from ite_eq_right hWM]
    have hNo : S ∉ W := by simp [hW0]
    simp only [coefficient, ite_eq_right hNo, neg_mul, one_mul]
    exact neg_le_neg (hy W hi).1

private lemma fixed_readout (M : Finset (Finset ι)) (r : ℕ)
    (W : Finset (Finset ι)) :
    low M r W ≤ fixedValue M r W ∧ fixedValue M r W ≤ high M r W ∧
      (fixedValue M r W - low M r W) % 2 = 0 := by
  have hSpan : high M r W = low M r W + 2 * (((axesAt M W).card * (r/2) : ℕ) : ℤ) :=
    span (axesAt M W).card r
  unfold fixedValue
  split <;> omega

private theorem extend_mixed (M : Finset (Finset ι)) (r : ℕ)
    (y : mixed M → ℤ)
    (hy : ∀ j, low M r j.val ≤ y j ∧ y j ≤ high M r j.val ∧
      (y j - low M r j.val) % 2 = 0) :
    ∃ z : Finset (Finset ι) → ℤ,
      (∀ W ∈ groups M, low M r W ≤ z W ∧ z W ≤ high M r W ∧
        (z W-low M r W) % 2 = 0) ∧
      ∀ S, (∑ W ∈ groups M, coefficient S W * z W) =
        (∑ W : mixed M, coefficient S W.val * y W) +
          (∑ W ∈ groups M \ mixed M, coefficient S W * fixedValue M r W) := by
  classical
  let z (W : Finset (Finset ι)) := if h : W ∈ mixed M then y ⟨W,h⟩ else fixedValue M r W
  refine ⟨z, fun W _ => ?_, fun S => ?_⟩
  · by_cases hW : W ∈ mixed M
    · simpa only [z, dite_eq_left hW] using hy ⟨W,hW⟩
    · simpa only [z, dite_eq_right hW] using fixed_readout M r W
  · rw [← sum_sdiff (mixed_subset M) (f := fun W => coefficient S W * z W)]
    rw [add_comm (∑ W : mixed M, coefficient S W.val * y W)]
    congr 1
    · apply sum_congr rfl
      intro W hW
      simp only [z, dite_eq_right (mem_sdiff.mp hW).2]
    · rw [← sum_coe_sort]
      apply sum_congr rfl
      intro W _
      simp only [z, dite_eq_left W.property]

end D5.S3.Combinatorics.Polycubes.MembershipParityFill
namespace D5.S3.Combinatorics.Polycubes.MembershipParityFill

open Finset Set
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

/-- The attained continuous optimum on the occupied mixed groups lies above
the original grid score by at most the interior-coordinate rounding allowance. -/
theorem rectangle_signed_group_rounding {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (hS : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D) (M : Finset (Finset (Fin k))) :
    let T := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := T.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    ∃ x ∈ K, (∀ y ∈ K, y none ≤ x none) ∧
      (gridLevel (signFamily L R D) hS r : ℝ) ≤ x none ∧
      x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) + min (mixed M).card (if M.card = 3 then 1 else M.card-1) := by
  classical
  intro T F hMF hgen a offset K
  have hM : M.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    have hpos : posSet (alignedSigns e s) ∈ F :=
      mem_image_of_mem _ (alignedSigns_mem e hs)
    obtain ⟨U, hU, _⟩ := hgen _ hpos
    exact ⟨U, hU⟩
  let _ : Nonempty M := ⟨⟨hM.choose,hM.choose_spec⟩⟩
  have hSpan (W : mixed M) : high M r W.val =
      low M r W.val + 2 * (((axesAt M W.val).card * (r/2) : ℕ) : ℤ) :=
    span (axesAt M W.val).card r
  have hLow (W : mixed M) : low M r W.val ≤ high M r W.val := by rw [hSpan]; omega
  have hParity (W : mixed M) : (high M r W.val-low M r W.val) % 2 = 0 := by
    rw [hSpan]
    omega
  have hCoeff (S : M) (W : mixed M) : a S W = 1 ∨ a S W = -1 := by
    dsimp [a, coefficient]
    split <;> norm_num
  obtain ⟨x, hx, hmax, z, hz, hrows⟩ := signed_parity_approximation
    (fun i : mixed M => low M r i.val) (fun i : mixed M => high M r i.val)
    a offset hLow hParity hCoeff
  refine ⟨x, hx, hmax, ?_, ?_⟩
  · let P := gridLevel (signFamily L R D) hS r
    obtain ⟨y, hy, hscore⟩ :=
      (compressed_rectangle_scores L R D r e hS hk M P hMF hgen).1 le_rfl
    let v : Option (mixed M) → ℝ := fun
      | none => P
      | some W => y W.val
    apply hmax v
    refine ⟨?_, ?_⟩
    · intro W
      obtain ⟨hl, hu, _⟩ := hy W.val (mixed_subset M W.property)
      change (low M r W.val : ℝ) ≤ (y W.val : ℝ) ∧ (y W.val : ℝ) ≤ high M r W.val
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    · intro S
      have hactual := hscore S.val S.property
      have hfixed := fixed_mono M r S.val S.property y fun W hW =>
        ⟨(hy W hW).1, (hy W hW).2.1⟩
      have hval := hactual.trans hfixed
      rw [← sum_coe_sort] at hval
      change (P : ℝ) ≤ offset S + ∑ i, a S i * (y i.val : ℝ)
      rw [add_comm]
      dsimp [offset, a]
      exact_mod_cast hval
  · obtain ⟨y, hy, hsum⟩ := extend_mixed M r z hz
    let scores := M.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    have hscores := hM.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    let p := scores.min' hscores
    have hle : p ≤ gridLevel (signFamily L R D) hS r := by
      apply (compressed_rectangle_scores L R D r e hS hk M p hMF hgen).2
      exact ⟨y, hy, fun S hSm => min'_le scores _ (mem_image_of_mem _ hSm)⟩
    obtain ⟨S,hSm,hSscore⟩ := mem_image.mp (min'_mem scores hscores)
    change (∑ W ∈ groups M, coefficient S W * y W) = p at hSscore
    have hbound := hrows ⟨S,hSm⟩
    simp only [Fintype.card_coe] at hbound
    have hread : (p : ℝ) = offset ⟨S,hSm⟩ + ∑ i, a ⟨S,hSm⟩ i * (z i : ℝ) := by
      rw [← hSscore, hsum S, add_comm]
      dsimp [offset, a]
      push_cast
      rfl
    rw [← hread] at hbound
    have hcast : (p : ℝ) ≤ (gridLevel (signFamily L R D) hS r : ℝ) := by exact_mod_cast hle
    linarith only [hbound,hcast]

end D5.S3.Combinatorics.Polycubes.MembershipParityFill
