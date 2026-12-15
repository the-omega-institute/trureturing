import NativeSlotRawLimit
namespace NativeSlotCritical
open NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotRawLimit
noncomputable section

def test (v : Vec) := delta (extend v) 1

theorem bound (y h t r c : ℝ) (u v : Vec) (pt : 0 < t)
    (a : ∀ i, |u i-traceAt y h i t| ≤ r*t)
    (b : ∀ i, |v i-traceAt y h i (-t)| ≤ r*t) :
    |test (raw t c u v) - test (probe y h t)| ≤ 8*r := by
  let w := fun i => u i - traceAt y h i t + (v i - traceAt y h i (-t))
  have l (i) : |w i| ≤ 2*(r*t) := by
    unfold w
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (a i),abs_le.mp (b i)]
  have eq : test (raw t c u v) - test (probe y h t) =
      (w 0 - 2*w 1 + w 2)/t := by
    norm_num [test,delta,extend,raw,NativeSlotRawProbe.identity,w]
    ring
  rw [eq,abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
  constructor <;> linarith [abs_le.mp (l 0),abs_le.mp (l 1),abs_le.mp (l 2)]

theorem safeMiss (B y h t r : ℝ) (pt : 0 < t) (q : 0 ≤ r)
    (crit : r = level B/144) (miss : ¬Hit y h 1) :
    (∀ (c : ℝ) (u v : Vec), |c-full y h| ≤ r*t →
      (∀ i, |u i-traceAt y h i t| ≤ r*t) →
      (∀ i, |v i-traceAt y h i (-t)| ≤ r*t) →
      (rule B (raw t c u v) 1 ↔ Hit y h 1)) ↔ test (probe y h t) = 0 := by
  constructor
  · intro ok
    have z := mul_nonneg q pt.le
    have l (s : ℝ) (hs : |s| ≤ r*t) : |test (probe y h t) + 8*s/t| ≤ level B/18 := by
      have b (a : ℝ) (i : Fin 18) : |side y h a s i-traceAt y h i a| ≤ r*t := by
        unfold side
        split <;> simpa using hs
      have e := mt (ok (full y h) (side y h t s) (side y h (-t) s)
        (by simpa using z) (b t) (b (-t))).mp miss
      unfold rule at e
      rw [effect] at e
      exact le_of_not_gt e
    have a := l (r*t) (abs_of_nonneg z).le
    have b := l (-(r*t)) (by rw [abs_neg,abs_of_nonneg z])
    rw [show 8*(r*t)/t = 8*r by field_simp] at a
    rw [show 8*(-(r*t))/t = -(8*r) by field_simp] at b
    linarith [abs_le.mp a,abs_le.mp b]
  intro zero c u v _ a b
  have l := bound y h t r c u v pt a b
  rw [zero,sub_zero] at l
  change (level B/18 < |test (raw t c u v)| ↔ _)
  exact iff_of_false (by linarith) miss

#print axioms bound
#print axioms safeMiss
end
end NativeSlotCritical
