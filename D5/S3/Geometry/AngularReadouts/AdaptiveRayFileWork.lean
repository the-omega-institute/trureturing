/- GID: D5/S3/Geometry/AngularReadouts/AdaptiveRayFileWork
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AdaptiveRayFileWork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Charging only the executed Boolean operations of the adaptive divider gives a quadratic bound on all file inputs and a matching accepted family. -/
import D5.S3.Geometry.AngularReadouts.AdaptiveQuotientWork
import D5.S3.Geometry.AngularReadouts.QuotientBitBudget
import D5.S3.Geometry.AngularReadouts.CornerDivisionLowerBound

namespace D5.S3.Geometry.AngularReadouts.AdaptiveRayFileWork
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk BinaryRayTrace BinaryDepthReader
open BinaryRayDivisionWork RectangularQueryFile RectangularFileCharges
set_option autoImplicit false

private def charge (w t : ℕ) := 6*w + 15*w*t.size

private theorem paid (w t : ℕ) : charge w t ≤ (21*w)*(t+1).size := by
  have size := Nat.size_le_size (Nat.le_succ t)
  have pos := Nat.size_pos.mpr (Nat.succ_pos t)
  have lo := Nat.mul_le_mul_left (6*w) pos
  have hi := Nat.mul_le_mul_left (15*w) size
  unfold charge; nlinarith only [lo,hi]

private theorem step_spec (w : ℕ) (p : Ray) (bound : mass p < 2^w) :
    let step := nextUsing (w:=w) AdaptiveQuotientWork.divide p
    step.1 = next p ∧ match step.1 with
      | none => step.2=0
      | some (_,r) => mass r ≤ mass p ∧ step.2+(21*w)*potential r ≤ (21*w)*potential p := by
  simp only [nextUsing,next]
  by_cases stop : spread p=0
  · simp [stop]
  simp only [stop,ite_false]
  cases h : peel p with
  | none => simp
  | some pair =>
    obtain ⟨d,q⟩ := pair
    have le := peel_mass _ _ _ h
    by_cases center : d=0
    · subst d
      simp [potential,(central_change _ _ h).1]
    · have eq := corner_using (w:=w) AdaptiveQuotientWork.divide (charge w)
        AdaptiveQuotientWork.divide_spec d q (peel_positive _ _ _ h) (le.trans_lt bound)
      simp only [center,ite_false,eq,Bind.bind,Option.bind,pure,true_and]
      have shrink := corner_shrinks _ _ _ h center
      have bits := QuotientBitBudget.corner_budget _ _ _ h center
      have budget := Nat.mul_le_mul_left (21*w) bits
      rw [Nat.mul_add] at budget
      exact ⟨by omega,(Nat.add_le_add_right (paid w (ones q)) _).trans budget⟩

def read (depth : ℕ) (p : Ray) :=
  walkUsing (nextUsing (w:=(mass p).size) AdaptiveQuotientWork.divide) (budget p) depth p

theorem total (depth : ℕ) (p : Ray) :
    (read depth p).1 = readAt depth p ∧ (read depth p).2 ≤ 42*(mass p).size^2 := by
  let w := (mass p).size
  have large := Nat.lt_size_self (mass p)
  obtain ⟨out,cost⟩ := walk_bound _ w (21*w) (step_spec w) (budget p) depth p large
  have pot : potential p ≤ 2*w := by
    apply Nat.size_le.mpr
    rw [Nat.mul_comm 2,pow_mul]
    exact Nat.pow_lt_pow_left large (by decide)
  exact ⟨out,cost.trans ((Nat.mul_le_mul_left _ pot).trans (le_of_eq (by dsimp [w]; ring)))⟩

abbrev inspect := inspectUsing read

/-- Divider work counts operations on the selected branch of the sequential procedure. -/
theorem all_files (data proof : List Bool) :
    let r := inspect data proof
    let L := data.length
    r.accepted = verifyFile data proof ∧ r.fieldWork ≤ 2*(L+1)^2 ∧
      2*r.keyComparisons ≤ L^2 ∧ r.dividerGates ≤ 42*(L+2)^2 :=
  all_files_using read (fun b => 42*b^2) (fun _ _ h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) total data proof

theorem accepted_files (k : ℕ) :
    let q := CornerDivisionLowerBound.query k
    let L := (file q).length
    let r := inspect (file q) (ticket q.box)
    r.accepted = true ∧ k ≤ L ∧ r.dividerGates = 6*(mass q.box).size*(3*k) ∧
      6*((L-22)/8)^2 ≤ r.dividerGates := by
  let m := 3*k
  let p := CornerDivisionLowerBound.ray m
  let w := (mass p).size
  let q := CornerDivisionLowerBound.query k
  let L := (file q).length
  have fixed := CornerDivisionLowerBound.accepted_files k
  have yes := (RectangularFileCharges.all_files (file q) (ticket p)).1.symm.trans fixed.1
  obtain ⟨depth,bits,_⟩ := CornerDivisionLowerBound.attained m
  have cap : m ≤ budget p := by
    change m ≤ 2*w at depth
    change m ≤ (2*w+1)*(w+1); nlinarith
  have cost := CornerDivisionLowerBound.repeated_cost (w:=w) AdaptiveQuotientWork.divide (charge w)
    AdaptiveQuotientWork.divide_spec m (budget p) (Nat.lt_size_self _) cap
  have exactCost : (inspect (file q) (ticket p)).dividerGates = 6*w*m := by
    have chargeEq := ticket_using read q p (show p ≤ q.box from le_rfl)
    exact chargeEq.trans (cost.trans (by simp [charge]))
  refine ⟨(all_files ..).1.trans yes,fixed.2.1,exactCost,?_⟩
  change 6*((L-22)/8)^2 ≤ (inspect (file q) (ticket p)).dividerGates
  rw [exactCost,pow_two,← Nat.mul_assoc]
  have len : L ≤ 8*w+6 := CornerDivisionLowerBound.file_size k
  change w ≤ m+2 at bits
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) (by omega)

end D5.S3.Geometry.AngularReadouts.AdaptiveRayFileWork
