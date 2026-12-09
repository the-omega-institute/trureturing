/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedCoverage
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=checker; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.markedEightSchedule_has_checked_certificate; instance=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Certificates/Part01.cases0_checked
   digest: Exact search and correctness of the filtered marked sweep enumeration. -/
import D5.S3.Geometry.LineAllEvenTenPoint.ExactDeficitSweep

namespace LineAllEven42059.Sweep

def allowedWithoutFour (mark : ℕ) (e : Event) : Bool :=
  !isolatedMarkedFour mark e && localDeficitTwo (markedWeights mark) e

def nextWithoutFour (mark : ℕ) (order : Order) : List Event :=
  (admissibleEvents order).filter (allowedWithoutFour mark)

def terminalOrder : Order := (List.range 8).reverse

def searchWithoutFour (mark : ℕ) (fuel : ℕ) (order : Order) : List Schedule :=
  filteredSchedules (allowedWithoutFour mark) terminalOrder fuel order

theorem searchWithoutFour_step (mark fuel : ℕ) (order : Order) :
    searchWithoutFour mark (fuel + 1) order =
      (if order = terminalOrder then [[]] else []) ++
        (nextWithoutFour mark order).flatMap fun e =>
          (searchWithoutFour mark fuel (afterEvent e)).map (e :: ·) := rfl

private theorem flatMap_filter_by {α β : Type} (p : α → Bool) (g : α → List β)
    (l : List α) :
    (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, ih]

theorem searchWithoutFour_eq_filter (mark fuel : ℕ) (order : Order) :
    searchWithoutFour mark fuel order =
      (filteredSchedules (localDeficitTwo (markedWeights mark)) terminalOrder fuel order).filter
        (fun path => path.all fun event => !isolatedMarkedFour mark event) := by
  induction fuel generalizing order with
  | zero =>
    simp only [searchWithoutFour, filteredSchedules]
    split <;> rfl
  | succ f ih =>
    rw [searchWithoutFour_step, filteredSchedules, List.filter_append]
    have hleaf : (List.filter (fun path : Schedule =>
        path.all fun event => !isolatedMarkedFour mark event)
        (if order = terminalOrder then [[]] else [])) =
        (if order = terminalOrder then [[]] else []) := by split <;> rfl
    rw [hleaf, List.filter_flatMap]
    simp only [nextWithoutFour, allowedWithoutFour, flatMap_filter_by]
    apply congrArg (fun x => (if order = terminalOrder then [[]] else []) ++ x)
    apply List.flatMap_congr
    intro e _
    rw [List.filter_map, ih]
    have pred (p : Schedule) : (fun path : Schedule =>
        path.all fun event => !isolatedMarkedFour mark event) (e :: p) =
        (!isolatedMarkedFour mark e && p.all fun event => !isolatedMarkedFour mark event) := rfl
    simp only [Function.comp_def, pred]
    by_cases h₁ : isolatedMarkedFour mark e = true <;>
      by_cases h₂ : localDeficitTwo (markedWeights mark) e = true <;>
      simp [h₁, h₂]

theorem searchWithoutFour_eq (mark : ℕ) :
    searchWithoutFour mark 14 (List.range 8) = markedEightSchedulesWithoutFourAt mark :=
  searchWithoutFour_eq_filter mark 14 (List.range 8)

end LineAllEven42059.Sweep

#print axioms LineAllEven42059.Sweep.searchWithoutFour_eq
