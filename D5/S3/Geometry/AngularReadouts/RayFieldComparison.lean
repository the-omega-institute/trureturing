/- GID: D5/S3/Geometry/AngularReadouts/RayFieldComparison
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayFieldComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Comparing a binary coordinate against a fixed natural cap uses one copy of each lower-bit comparison, giving linear size and degree. -/
import D5.S3.Geometry.AngularReadouts.RayLiftWiring

namespace D5.S3.Geometry.AngularReadouts.RayFieldComparison
open BooleanLookupFormula RayLiftWiring RayTableauBits
set_option autoImplicit false
variable {σ R : Type*} [CommRing R]

/-- Compare the low w bits of the field with the low w bits of the cap. -/
def low (bit : ℕ → Formula σ) (cap : ℕ) : ℕ → Formula σ
  | 0 => .scalar 1
  | w+1 =>
    if cap.testBit w then .sub (.scalar 1) (.mul (bit w) (.sub (.scalar 1) (low bit cap w)))
    else .mul (.sub (.scalar 1) (bit w)) (low bit cap w)

private theorem split_bits (x w : ℕ) :
    x % 2^(w+1) = x % 2^w + (if x.testBit w then 2^w else 0) := by
  rw [pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : x / 2^w % 2=1
  · simp [e]
  · have z : x / 2^w % 2=0 := by omega
    simp [z]

theorem low_eval (bit : ℕ → Formula σ) (c : ℚ →+* R) (v : σ → R) (x cap : ℕ)
    (h : ∀ j, (bit j).eval c v=if x.testBit j then 1 else 0) (w : ℕ) :
    (low bit cap w).eval c v=if x%2^w≤cap%2^w then 1 else 0 := by
  induction w with
  | zero => simp [low,Formula.eval,Nat.mod_one]
  | succ w ih =>
    have pos : 0<2^w := by positivity
    have hx := Nat.mod_lt x pos
    have hc := Nat.mod_lt cap pos
    rw [split_bits x w,split_bits cap w]
    cases a : cap.testBit w <;> cases b : x.testBit w <;>
      simp [low,a,b,Formula.eval,h,ih] <;> omega

theorem low_bounds (bit : ℕ → Formula σ) (cap w : ℕ)
    (h : ∀ j, (bit j).gates=0 ∧ (bit j).degree≤1) :
    (low bit cap w).gates≤3*w ∧ (low bit cap w).degree≤w := by
  induction w with
  | zero => simp [low,Formula.gates,Formula.degree]
  | succ w ih =>
    obtain ⟨g,d⟩ := h w
    unfold low
    split <;> simp [Formula.gates,Formula.degree,g] <;> omega

def within (bit : ℕ → Formula σ) (cap w : ℕ) : Formula σ :=
  if 2^w≤cap then .scalar 1 else low bit cap w

theorem within_eval (bit : ℕ → Formula σ) (c : ℚ →+* R) (v : σ → R) (x cap w : ℕ) (small : x<2^w)
    (h : ∀ j, (bit j).eval c v=if x.testBit j then 1 else 0) :
    (within bit cap w).eval c v=if x≤cap then 1 else 0 := by
  unfold within
  split
  · rename_i big; simp [Formula.eval,small.le.trans big]
  · rename_i smallCap
    simpa only [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_of_not_ge smallCap)] using
      low_eval bit c v x cap h w

theorem within_bounds (bit : ℕ → Formula σ) (cap w : ℕ)
    (h : ∀ j, (bit j).gates=0 ∧ (bit j).degree≤1) :
    (within bit cap w).gates≤3*w ∧ (within bit cap w).degree≤w := by
  unfold within
  split
  · simp [Formula.gates,Formula.degree]
  · exact low_bounds bit cap w h

end D5.S3.Geometry.AngularReadouts.RayFieldComparison
