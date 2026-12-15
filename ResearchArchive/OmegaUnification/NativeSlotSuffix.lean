import NativeSlotOrbit
namespace NativeSlotSuffix
open NativeSlotRational NativeSlotFiber NativeSlotOrbit
open NativeSlotGate (Q units invariant step)
open scoped Quaternion

def signBit (p : Q) : Bool :=
  let v := view (step (pair 63) p)
  decide (0 < v.1 + v.2.1 + v.2.2)

def opposite : Q → Q | (a,b,c,d) => (-a,-b,-c,-d)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem finite : ∀ p ∈ units, ∀ q ∈ orbit p,
    (signBit q == signBit p) = ((q == p) || (q == opposite p)) := by decide +kernel

theorem bit (w : List Gate) :
    signBit (state w) = true ↔
      let v := image (evalQ (63 :: w))
      0 < v.1 + v.2.1 + v.2.2 := by
  rw [read]
  change signBit (state w) = true ↔
    let v := scale (view (step (pair 63) (state w)))
    0 < v.1 + v.2.1 + v.2.2
  unfold signBit
  generalize view (step (pair 63) (state w)) = q
  rcases q with ⟨a,b,c⟩
  simp only [scale,decide_eq_true_eq]
  rw [← add_div,← add_div,div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 4)]
  norm_cast

theorem identify (w v : List Gate)
    (h : image (evalQ w) = image (evalQ v)) (b : signBit (state w) = signBit (state v)) :
    evalQ w = evalQ v ∨ evalQ w = -evalQ v := by
  have a := finite (state v) (invariant _) (state w) ((same w v).mp h)
  have e : state w = state v ∨ state w = opposite (state v) := by
    simpa [b] using (congrArg (fun r => r = true) a.symm)
  rw [words,words]
  change decode (state w) = decode (state v) ∨ decode (state w) = -decode (state v)
  rcases e with e|e
  · exact Or.inl (congrArg decode e)
  right
  rw [e]
  generalize state v = q
  rcases q with ⟨a,b,c,d⟩
  apply Quaternion.ext <;> simp [decode,opposite,neg_div]

theorem propagate (w v : List Gate) (h : evalQ w = -evalQ v) (s : List Gate) :
    evalQ (s ++ w) = -evalQ (s ++ v) := by
  induction s with
  | nil => exact h
  | cons g s ih => simp only [List.cons_append,evalQ,ih,action,twoSided,mul_neg,neg_mul]

theorem complete (w v : List Gate) :
    (∀ s : List Gate, image (evalQ (s ++ w)) = image (evalQ (s ++ v))) ↔
      evalQ w = evalQ v ∨ evalQ w = -evalQ v := by
  constructor
  · intro h
    apply identify w v (h [])
    have j : image (evalQ (63 :: w)) = image (evalQ (63 :: v)) := h [63]
    apply Bool.eq_iff_iff.mpr
    rw [bit,bit,j]
  · rintro (h|h) s
    · have j : evalQ (s ++ w) = evalQ (s ++ v) := by
        induction s with
        | nil => exact h
        | cons g s ih => simp only [List.cons_append,evalQ,ih]
      rw [j]
    rw [propagate w v h s]
    simp [image,axisQ]

theorem needed :
    image (evalQ []) = image (evalQ [5]) ∧ signBit (state []) ≠ signBit (state [5]) := by
  rw [same]
  decide +kernel

#print axioms needed
#print axioms finite
#print axioms bit
#print axioms identify
#print axioms propagate
#print axioms complete
end NativeSlotSuffix
