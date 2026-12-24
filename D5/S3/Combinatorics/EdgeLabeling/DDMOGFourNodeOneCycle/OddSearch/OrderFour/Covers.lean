/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Covers
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Certificate.check15_orderFour; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size6Second2.check15_4_size6_second2
   digest: Completeness of balanced-cover generation and rejection at order four. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards
import Batteries.Tactic.OpenPrivate

/-! Balanced covers for length fifteen with magnitude support one through four. -/

set_option autoImplicit false
open scoped List

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

open private cover15_complete cover15_data CoverPath split_data filter_eq_of_sublist
  budget_three max_sum max_side_ge_two absSum assign15 assign15_complete
  CoverPath.length_eq CoverPath.offset_count CoverPath.nonempty_points from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

namespace OrderFour

private def maxSide (s : Split) : ℕ := max s.plus.length s.minus.length

private def enoughRoom (fuel len extra : ℕ) : Bool :=
  decide (3 * fuel ≤ len ∧ len ≤ 4 * fuel + 2 * extra)

private def candidates (a : ℕ) (later : List ℕ) (size : ℕ) : List Split :=
  if size = 2 then
    later.filterMap fun b =>
      let c := 4 + a + b
      if later.contains c then some ⟨[a, b], [c]⟩ else none
  else
    (later.sublistsLen size).flatMap (splitsOfRest 4 a)

private theorem triple_form {a b c : ℕ} {s : Split}
    (hab : a < b) (hbc : b < c) (hs : s ∈ splitsOfRest 4 a [b, c]) :
    s = ⟨[a, b], [c]⟩ ∧ c = 4 + a + b := by
  have hsub : [b, c].sublists = [[], [b], [c], [b, c]] := rfl
  rw [splitsOfRest_eq] at hs
  obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hs
  rw [hsub] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [Bool.cond_eq_ite] at eq
  split at eq
  · rename_i hb
    cases eq
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [shiftedSum, (ne_of_lt hbc), (ne_of_gt hbc)] at hb ⊢ <;> omega
  · contradiction

private theorem candidates_complete {a k : ℕ} {later rest : List ℕ} {s : Split}
    (sorted : (a :: later).Pairwise (· < ·))
    (hr : rest ∈ later.sublistsLen k) (hs : s ∈ splitsOfRest 4 a rest) :
    s ∈ candidates a later k := by
  unfold candidates
  split
  · subst k
    obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hr
    obtain ⟨b, c, rfl⟩ := List.length_eq_two.mp len
    have ⟨low, hs'⟩ := List.pairwise_cons.mp (sorted.sublist (sub.cons_cons a))
    obtain ⟨rfl, hc⟩ := triple_form (low b (by simp))
      ((List.pairwise_cons.mp hs').1 c (by simp)) hs
    exact List.mem_filterMap.mpr ⟨b, sub.subset (by simp), by
      rw [← hc]
      simp [sub.subset (by simp : c ∈ [b, c])]⟩
  · exact List.mem_flatMap.mpr ⟨rest, hr, hs⟩

-- Each remaining group has a larger side of size at least two. The extra
-- budget counts labels on those sides beyond two per group.
private def cover (fuel : ℕ) (unused : List ℕ) (extra : ℕ)
    (test : List Split → Bool) : Bool :=
  match fuel, unused with
  | 0, unused => unused.isEmpty && (extra == 0) && test []
  | _ + 1, [] => false
  | 1, a :: later => (splitsOfRest 4 a later).any fun s => test [s]
  | fuel + 2, a :: later =>
    (List.range' 2 (2 + 2 * extra)).any fun size =>
      enoughRoom (fuel + 1) (later.length - size) extra &&
        (candidates a later size).any fun s =>
          decide (maxSide s ≤ 2 + extra) &&
            cover (fuel + 1) (later.filter fun x => !s.points.contains x)
              (extra - (maxSide s - 2)) (test ∘ (s :: ·))

private theorem total_bounds (ss : List Split)
    (lo : ∀ s ∈ ss, 2 ≤ maxSide s)
    (small : ∀ s ∈ ss, 3 ≤ s.points.length) :
    2 * ss.length ≤ (ss.map maxSide).sum ∧
    3 * ss.length ≤ (ss.flatMap Split.points).length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun t ht => lo t (by simp [ht])) (fun t ht => small t (by simp [ht]))
    have h₃ := lo s (by simp)
    have h₄ := small s (by simp)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem cover_complete {fuel extra : ℕ} {unused : List ℕ} {ss : List Split}
    (path : CoverPath 4 fuel unused ss) (sorted : unused.Pairwise (· < ·))
    (lo : ∀ s ∈ ss, 2 ≤ maxSide s)
    (small : ∀ s ∈ ss, 3 ≤ s.points.length)
    (sizeSum : (ss.map maxSide).sum = 2 * fuel + extra)
    (test : List Split → Bool) (hit : test ss = true) :
    cover fuel unused extra test = true := by
  induction path generalizing extra test with
  | done =>
    have : extra = 0 := by simpa using sizeSum.symm
    simp [cover, this, hit]
  | last hs => exact List.any_eq_true.mpr ⟨_, hs, hit⟩
  | @step fuel a later s ss hs path ih =>
    obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hs
    obtain ⟨rest, hr, hs⟩ := List.mem_flatMap.mp hr
    obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hr
    have hl := (List.pairwise_cons.mp sorted).2
    have nd := hl.nodup
    have hlen := (split_data (nd.sublist sub) hs).1.length_eq
    rw [List.length_cons, len] at hlen
    have lo' (t) (ht : t ∈ ss) := lo t (by simp [ht])
    have small' (t) (ht : t ∈ ss) := small t (by simp [ht])
    have ⟨lb, minLen⟩ := total_bounds ss lo' small'
    have sz := CoverPath.length_eq path
    have rem := CoverPath.offset_count path (nd.filter _)
    have htotal := CoverPath.offset_count (CoverPath.step (List.mem_flatMap.mpr ⟨k, hk, List.mem_flatMap.mpr
      ⟨rest, hr, hs⟩⟩) path) sorted.nodup
    simp only [List.flatMap_cons, List.length_append, hlen, List.length_cons, rem] at htotal
    have count : later.length - k = (ss.flatMap Split.points).length := by omega
    have bound (ts : List Split) :
        (ts.flatMap Split.points).length ≤ 2 * (ts.map maxSide).sum := by
      have h := max_sum ts
      change _ + _ = 2 * (ts.map maxSide).sum at h
      omega
    have rBound := bound ss
    have sBound := bound [s]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hlen] at sBound
    have l := lo s (by simp)
    simp only [List.map_cons, List.sum_cons] at sizeSum
    have kMem : k ∈ List.range' 2 (2 + 2 * extra) := by
      simp only [List.mem_range'_1]
      have := List.mem_range'_1.mp hk
      omega
    have nextSum : (ss.map maxSide).sum = 2 * (fuel + 1) + (extra - (maxSide s - 2)) := by
      omega
    have next := ih (hl.filter _) lo' small' nextSum (test ∘ (s :: ·)) hit
    rw [cover, List.any_eq_true]
    refine ⟨k, kMem, Bool.and_eq_true_iff.mpr ⟨?_, List.any_eq_true.mpr
      ⟨s, candidates_complete sorted hr hs, Bool.and_eq_true_iff.mpr ⟨by
        apply decide_eq_true
        omega, next⟩⟩⟩⟩
    simp only [enoughRoom, decide_eq_true_eq, count]
    constructor <;> omega

/-- The original checker first chooses a signed balanced split containing offset one. -/
def firstGroups (size b : ℕ) : List Split :=
  ((List.range' (b + 1) (15 - b)).sublistsLen (size - 2)).flatMap
    fun tail => splitsOfRest 4 1 (b :: tail)

/-- Check the remaining covers of a fixed first split. -/
def checkFirst (s : Split) (test : List Split → Bool) : Bool :=
  decide (maxSide s ≤ 3) &&
    cover 3 ((List.range' 2 14).filter fun x => !s.points.contains x)
      (3 - maxSide s) (test ∘ (s :: ·))

/-- Test the signed assignments for the covers of this first group. -/
def checkGroup (s : Split) : Bool :=
  checkFirst s (fun ss => assign15 ss (offsets 4) [] 0)

/-- Every order-four witness has one of the checked first splits and remaining covers. -/
theorem reject_of_first {size b : ℕ} (hb : b ∈ List.range' 2 14)
    (reject : ∀ s ∈ firstGroups size b, checkGroup s = false) :
    hasWitness15InFirstGroup 4 size b = false := by
  apply List.any_eq_false.mpr
  intro tail ht hit
  obtain ⟨s, hs, hit⟩ := List.any_eq_true.mp hit
  let later := List.range' 2 14
  let unused := later.filter (fun x => !s.points.contains x)
  have sorted : later.Pairwise (· < ·) := List.pairwise_lt_range'
  have hl := sorted.nodup
  have hu := hl.filter fun x => !s.points.contains x
  obtain ⟨ss, hperm, hbal, hpath, htest⟩ :=
    cover15_data hu (cover15_complete 4 3 hu _ hit)
  have part : b :: tail <+ later := by
    have hbr := List.mem_range'_1.mp hb
    have pre : later = List.range' 2 (b - 2) ++ b :: List.range' (b + 1) (15 - b) := by
      change List.range' 2 14 = _
      calc
        List.range' 2 14 = List.range' 2 ((b - 2) + (15 - b + 1)) := by
          rw [show (b - 2) + (15 - b + 1) = 14 by omega]
        _ = _ := by rw [← List.range'_append_1, show 2 + (b - 2) = b by omega]; rfl
    rw [pre]
    exact ((List.mem_sublistsLen.mp ht).1.cons_cons b).trans (List.sublist_append_right ..)
  obtain ⟨hp, hbals⟩ := split_data (hl.sublist part) hs
  have filterEq : later.filter s.points.contains = b :: tail := by
    apply filter_eq_of_sublist hl part
    intro x hx
    have hx' : x ∈ List.range' 2 14 := hx
    have xne : x ≠ 1 := by have := List.mem_range'_1.mp hx'; omega
    simp [hp.mem_iff, xne]
  have all : ((s :: ss).flatMap Split.points).Perm (offsets 15) := by
    rw [List.flatMap_cons]
    apply (hp.append hperm).trans
    rw [← filterEq]
    exact (List.filter_append_perm s.points.contains later).cons 1
  have bal (t : Split) (hm : t ∈ s :: ss) :
      shiftedSum 4 t.plus = shiftedSum 4 t.minus := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hbals
    · exact hbal _ hm
  have belongs (t : Split) (hm : t ∈ s :: ss) :
      t.points <+ (s :: ss).flatMap Split.points := by
    obtain ⟨pre, post, eq⟩ := List.append_of_mem hm
    rw [eq, List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)
  have ne (t : Split) (hm : t ∈ s :: ss) : t.points ≠ [] := by
    rcases List.mem_cons.mp hm with rfl | hm
    · intro eq
      have h := hp.length_eq
      simp [eq] at h
    · exact CoverPath.nonempty_points hpath _ hm
  have lo (t : Split) (hm : t ∈ s :: ss) : 2 ≤ maxSide t :=
    max_side_ge_two (by decide) t ((all.symm.nodup List.nodup_range').sublist (belongs t hm))
      (ne t hm) (bal t hm)
  have nonempty (t : Split) (hm : t ∈ s :: ss) :
      0 < t.plus.length ∧ 0 < t.minus.length := by
    have hne := ne t hm
    have hbal := bal t hm
    cases t with
    | mk p q =>
      cases p <;> cases q <;> simp [Split.points, shiftedSum, Nat.mul_succ] at *
  change ((s :: ss).countP (fun t => t.imbalance != 0) != 1) &&
    assign 15 (s :: ss) (offsets 4) [] 0 = true at htest
  have good := Bool.and_eq_true_iff.mp htest
  have budget : absSum (s :: ss) = 3 := budget_three (by decide) all bal (bne_iff_ne.mp good.1)
  have total := max_sum (s :: ss)
  rw [all.length_eq, budget] at total
  change 15 + 3 = 2 * (maxSide s + (ss.map maxSide).sum) at total
  have lo' (t : Split) (hm : t ∈ ss) := lo t (List.mem_cons_of_mem s hm)
  have small (t : Split) (hm : t ∈ ss) : 3 ≤ t.points.length := by
    have h := lo' t hm
    have pos := nonempty t (List.mem_cons_of_mem s hm)
    simp only [maxSide, max_def] at h
    simp only [Split.points, List.length_append]
    split at h <;> omega
  have low := (total_bounds ss lo' small).1
  rw [CoverPath.length_eq hpath] at low
  have sl := lo s (by simp)
  have high : maxSide s ≤ 3 := by omega
  have tailSum : (ss.map maxSide).sum = 2 * 3 + (3 - maxSide s) := by omega
  have checked := cover_complete hpath (sorted.filter _) lo' small tailSum
    (fun ts => assign15 (s :: ts) (offsets 4) [] 0)
    (assign15_complete _ _ _ _ good.2)
  have no := reject s (List.mem_flatMap.mpr ⟨tail, ht, hs⟩)
  unfold checkGroup checkFirst at no
  rw [decide_eq_true high, Bool.true_and] at no
  exact Bool.noConfusion (checked.symm.trans no)


/-- Run the checker on all first groups of the specified size and second offset. -/
def checkGroups (size b : ℕ) : Bool := (firstGroups size b).any checkGroup

/-- A complete negative first-group check rejects the corresponding coarse case. -/
theorem reject {size b : ℕ} (hb : b ∈ List.range' 2 14)
    (h : checkGroups size b = false) : hasWitness15InFirstGroup 4 size b = false :=
  reject_of_first hb (fun s hs => Bool.eq_false_iff.mpr (List.any_eq_false.mp h s hs))

#print axioms reject_of_first

end OrderFour
end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
