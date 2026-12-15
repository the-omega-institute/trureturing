import NativeSlotSharedCenter
namespace NativeSlotRawLimit
open NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotDecoder Real
noncomputable section

def side (y h t s : ℝ) : Vec := fun i =>
  traceAt y h i t + if i = 1 then -s else s

theorem effect (y h t s : ℝ) :
    delta (extend (raw t (full y h) (side y h t s) (side y h (-t) s))) 1 =
    delta (extend (probe y h t)) 1 + 8*s/t := by
  norm_num [delta,extend,raw,side,NativeSlotRawProbe.identity]
  ring

theorem falsePositive (B y h t r : ℝ) (p : 0 < t) (q : 0 ≤ r)
    (big : level B / 144 < r) :
    ∃ u v : Vec, (∀ i, |u i-traceAt y h i t| ≤ r*t) ∧
      (∀ i, |v i-traceAt y h i (-t)| ≤ r*t) ∧
      rule B (raw t (full y h) u v) 1 := by
  let d := delta (extend (probe y h t)) 1
  let s := if 0 ≤ d then r*t else -(r*t)
  have b (a : ℝ) (i : Fin 18) : |side y h a s i-traceAt y h i a| ≤ r*t := by
    have l := mul_nonneg q p.le
    unfold side s
    split_ifs <;> simp [abs_of_nonneg l]
  refine ⟨side y h t s,side y h (-t) s,b t,b (-t),?_⟩
  unfold rule
  rw [effect]
  change level B / 18 < |d + 8*s/t|
  unfold s
  split
  · rw [show 8*(r*t)/t = 8*r by field_simp]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [show 8*(-(r*t))/t = -(8*r) by field_simp]
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem obstruction (B r : ℝ) (p : 0 < B) (big : level B / 144 < r) :
    ∃ y h : ℝ, Valid B y h ∧ ¬Hit y h 1 ∧
      ∀ t : ℝ, 0 < t → ∃ u v : Vec, (∀ i, |u i-traceAt y h i t| ≤ r*t) ∧
        (∀ i, |v i-traceAt y h i (-t)| ≤ r*t) ∧
        rule B (raw t (full y h) u v) 1 := by
  have a := log_pos (by norm_num : (1:ℝ)<2)
  have f : 0 < floorSignal B := by unfold floorSignal; positivity
  have q : 0 ≤ r := by linarith [(better B p).1]
  let z := min B (log 2)/20
  have zp : 0 < z := by unfold z; positivity
  have cap : z+17*z ≤ B := by unfold z; linarith [min_le_left B (log 2)]
  refine ⟨z,z,⟨zp,zp,cap⟩,?_,fun t ht => falsePositive B z z t r ht q big⟩
  rintro ⟨m,e,_⟩
  norm_num at e
  have l : 1 < exp (z+z) := one_lt_exp_iff.mpr (by positivity)
  have u : exp (z+z) < 2 := by
    rw [← lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)]
    unfold z
    linarith [min_le_right B (log 2)]
  rw [e] at l u
  have i : 1 < m := by exact_mod_cast l
  have j : m < 2 := by exact_mod_cast u
  omega

#print axioms effect
#print axioms obstruction
end
end NativeSlotRawLimit
