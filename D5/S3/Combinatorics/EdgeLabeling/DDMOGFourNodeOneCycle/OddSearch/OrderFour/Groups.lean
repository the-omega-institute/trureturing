/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Groups
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size3Second2.check15_4_size3_second2; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderFour/Size3Second2.check15_4_size3_second2
   digest: Second-group search and soundness of finite list slices. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Covers

/-! Smaller certificate checks indexed by the actual balanced groups. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour

open private cover candidates enoughRoom maxSide from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour.Covers
open private assign15 from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.FineShards

private def afterFirst (s : Split) : List ℕ :=
  (List.range' 2 14).filter fun x => !s.points.contains x

/-- The possible second groups for a fixed first group. -/
def secondGroups (s : Split) : List Split :=
  let extra := 3 - maxSide s
  match afterFirst s with
  | [] => []
  | a :: later =>
    if maxSide s ≤ 3 then
      (List.range' 2 (2 + 2 * extra)).flatMap fun size =>
        if enoughRoom 2 (later.length - size) extra then
          (candidates a later size).filter fun t => decide (maxSide t ≤ 2 + extra)
        else []
    else []

/-- Check the final two groups once the first two have been chosen. -/
def checkSecond (s t : Split) : Bool :=
  let extra := 3 - maxSide s - (maxSide t - 2)
  let rest := (afterFirst s).tail.filter fun x => !t.points.contains x
  cover 2 rest extra (fun ts => assign15 (s :: t :: ts) (offsets 4) [] 0)

theorem checkGroup_eq_any_second (s : Split) :
    checkGroup s = (secondGroups s).any (checkSecond s) := by
  unfold checkGroup checkFirst secondGroups checkSecond
  change (decide (maxSide s ≤ 3) && cover 3 (afterFirst s) _ _) = _
  cases afterFirst s with
  | nil => simp [cover]
  | cons a later =>
    simp only [cover, List.tail_cons]
    by_cases hm : maxSide s ≤ 3
    · simp only [hm, decide_true, Bool.true_and, ite_true, List.any_flatMap]
      apply List.any_congr rfl
      intro k
      cases enoughRoom 2 (later.length - k) (3 - maxSide s) <;>
        simp [List.any_filter, Function.comp_def]
    · simp [hm]

/-- Check a contiguous slice of the list of choices. -/
def checkSlice {α : Type} (xs : List α) (test : α → Bool) (width i : ℕ) : Bool :=
  ((xs.drop (i * width)).take width).any test

theorem reject_slices {α : Type} (xs : List α) (test : α → Bool)
    {width count : ℕ} (pos : 0 < width) (size : xs.length ≤ count * width)
    (checked : ∀ i : Fin count, checkSlice xs test width i = false) :
    xs.any test = false := by
  apply List.any_eq_false.mpr
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have inside : j / width < count := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  let i : Fin count := ⟨j / width, inside⟩
  have rem := Nat.mod_lt j pos
  have idx := Nat.div_add_mod j width
  have eq : i.val * width + j % width = j := by
    simpa [i, Nat.mul_comm] using idx
  have inSlice : xs[j] ∈ (xs.drop (i.val * width)).take width := by
    have atIndex : j % width < ((xs.drop (i.val * width)).take width).length := by
      simp only [List.length_take, List.length_drop, Nat.lt_min]
      omega
    apply List.mem_iff_getElem.mpr
    refine ⟨j % width, atIndex, ?_⟩
    simp [List.getElem_take, List.getElem_drop, eq]
  exact List.any_eq_false.mp (checked i) _ inSlice

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderFour
