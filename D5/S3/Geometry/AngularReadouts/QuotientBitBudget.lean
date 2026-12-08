/- GID: D5/S3/Geometry/AngularReadouts/QuotientBitBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/QuotientBitBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The total binary length of the positive corner run counts on any finite native trace is bounded by twice the starting coordinate-sum width. -/
import D5.S3.Geometry.AngularReadouts.BinaryRayDivisionWork

namespace D5.S3.Geometry.AngularReadouts.QuotientBitBudget
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk BinaryRayTrace BinaryRayDivisionWork
set_option autoImplicit false

/-- Each paid corner consumes one tag even when the quotient itself is zero. -/
def bits (b : Batch) : ℕ := if b.1 = 0 then 0 else (b.2+1).size

theorem weighted_shrink (p q : Ray) (d : Fin 4) (h : peel p = some (d,q)) (corner : d ≠ 0) :
    (ones q+3)*mass (remainder q) ≤ 2*mass p := by
  let D := q.2.1+q.2.2
  let R := mass (remainder q)
  have good := peel_positive p q d h
  have cap : R ≤ 2*D := by
    have a := (residual q good).2
    change (remainder q).1 ≤ D at a
    change (remainder q).1 + q.2.1 + q.2.2 ≤ 2*(q.2.1+q.2.2)
    dsimp only [D] at a; omega
  have coord := congrArg Prod.fst (decomposition q good)
  change (remainder q).1 + ones q*D = q.1 at coord
  have massEq : mass p = R + (ones q+1)*D := by
    rw [corner_mass _ _ _ h corner,Nat.succ_mul]
    change q.1+q.2.1+q.2.2+D = (remainder q).1+q.2.1+q.2.2+(_+D)
    omega
  have mul := Nat.mul_le_mul_left (ones q+1) cap
  change (ones q+3)*R ≤ _
  rw [massEq]; nlinarith only [mul]

private theorem power_size (t : ℕ) (pos : 0 < t) : 2^t.size ≤ 2*t := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr pos).ne'
  have cap := Nat.lt_size.mp (show k < t.size by omega)
  rw [e,pow_succ]; omega

theorem corner_budget (p q : Ray) (d : Fin 4) (h : peel p = some (d,q)) (corner : d ≠ 0) :
    (ones q+1).size + potential (remainder q) ≤ potential p := by
  let t := ones q
  let R := mass (remainder q)
  have shrink := weighted_shrink p q d h corner
  change (t+3)*R ≤ 2*mass p at shrink
  have square : 8*(t+1) ≤ (t+3)^2 := by
    cases t with
    | zero => decide
    | succ u => nlinarith [Nat.zero_le (u^2)]
  have small := Nat.mul_le_mul_right (R^2) (power_size (t+1) (by omega))
  have large := Nat.mul_le_mul_right (R^2) square
  have massSq := Nat.mul_self_le_mul_self shrink
  have drop : R^2 * 2^(t+1).size ≤ (mass p)^2 := by nlinarith only [massSq,small,large]
  have pos : 0 < R := by
    have a := ((residual q (peel_positive p q d h)).1).1
    change 0 < (remainder q).1 + _ + _; omega
  have shift := Nat.size_shiftLeft (pow_pos pos 2).ne' (t+1).size
  rw [Nat.shiftLeft_eq_mul_pow] at shift
  have bound := Nat.size_le_size drop
  change (t+1).size + (R^2).size ≤ _
  unfold potential; omega

theorem next_budget (p r : Ray) (b : Batch) (e : next p = some (b,r)) :
    bits b + potential r ≤ potential p := by
  unfold next at e
  split at e
  · contradiction
  cases h : peel p with
  | none => simp [h] at e
  | some pair =>
    obtain ⟨d,q⟩ := pair
    by_cases center : d = 0
    · subst d
      simp [h] at e
      obtain ⟨rfl,rfl⟩ := e
      simp [bits,potential,(central_change _ _ h).1]
    · simp [h,center] at e
      obtain ⟨rfl,rfl⟩ := e
      simpa [bits,center] using corner_budget _ _ _ h center

/-- Includes the residual potential so that the estimate composes across traces. -/
theorem trace_budget (fuel : ℕ) (p : Ray) :
    let (bs,r) := trace fuel p
    (bs.map bits).sum + potential r ≤ potential p := by
  induction fuel generalizing p with
  | zero => simp [trace]
  | succ n ih =>
    cases e : next p with
    | none => simp [trace,e]
    | some pair =>
      obtain ⟨b,r⟩ := pair
      have step := next_budget _ _ _ e
      have tail := ih r
      simp only [trace,e,List.map_cons,List.sum_cons]
      omega

theorem linear_length (fuel : ℕ) (p : Ray) :
    (((trace fuel p).1).map bits).sum ≤ 2*(mass p).size := by
  have upper : potential p ≤ 2*(mass p).size := by
    apply Nat.size_le.mpr
    rw [Nat.mul_comm 2,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_size_self _) (by decide)
  have traceBound := trace_budget fuel p
  dsimp only at traceBound
  omega

end D5.S3.Geometry.AngularReadouts.QuotientBitBudget
