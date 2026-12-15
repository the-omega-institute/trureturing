import NativeSlotRetuned
import NativeSlotRawLimit
namespace NativeSlotRetunedLimit
open Filter Real NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotInterior NativeSlotDecoder NativeSlotRetuned NativeSlotRawLimit
open scoped Topology
noncomputable section

theorem bottleneck (B : ℝ) (p : 0 < B) :
    floorSignal (cut B)/144 < 17*floorSignal B/1296 := by
  have l := Nat.le_ceil (exp B)
  have n : 1 < ⌈exp B⌉₊ := by exact_mod_cast (one_lt_exp_iff.mpr p).trans_le l
  have m : (2:ℝ) ≤ ⌈exp B⌉₊ := by exact_mod_cast (show 2 ≤ ⌈exp B⌉₊ by omega)
  have e : exp B ≤ 2*exp (cut B) := by
    unfold cut
    rw [exp_log (by linarith : 0 < (⌈exp B⌉₊:ℝ)-1)]
    linarith
  have j : exp ((B-cut B)/2)^2 ≤ 2 := by
    rw [sq,← exp_add,show (B-cut B)/2+(B-cut B)/2 = B-cut B by ring,
      exp_sub,div_le_iff₀ (exp_pos _)]
    exact e
  have h : exp ((B-cut B)/2) < 17/9 := by nlinarith
  have w : floorSignal (cut B) = exp ((B-cut B)/2) * floorSignal B := by
    unfold floorSignal
    rw [← mul_assoc,← exp_add,show (B-cut B)/2 + -B/2 = -cut B/2 by ring]
  have pos : 0 < floorSignal B := by unfold floorSignal; positivity
  rw [w]
  linarith [mul_lt_mul_of_pos_right h pos]

def Works (B r : ℝ) := ∀ y h, Valid B y h →
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
    (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
    ∀ k, threshold B k < |test k (raw t c u w)| ↔ Hit y h k

theorem exactRange (rh : RiemannHypothesis) (B r : ℝ) (p : 0 < B) (q : 0 ≤ r) :
    Works B r ↔ r < floorSignal (cut B)/144 := by
  constructor
  · intro works
    by_contra! big
    obtain ⟨z,v,miss,fail⟩ := NativeSlotFiniteBend.failure rh B p
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < z/10 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by linarith [v.1] : 0 < z/10))] with t ht hu
      exact ⟨ht,hu⟩
    obtain ⟨t,ok,pt,st⟩ := ((works z z v).and small).exists
    have a (s : ℝ) (hs : |s| ≤ r*t) :
        |test 1 (probe z z t) + 8*s/t| ≤ floorSignal (cut B)/18 := by
      have b (x : ℝ) (i : Fin 18) : |side z z x s i-traceAt z z i x| ≤ r*t := by
        unfold side
        split <;> simpa using hs
      have e := mt (ok (full z z) (side z z t s) (side z z (-t) s)
        (by simp [mul_nonneg q pt.le]) (b t) (b (-t)) 1).mp (miss 1)
      unfold test at e
      rw [effect] at e
      exact le_of_not_gt e
    have l := a (r*t) (abs_of_nonneg (mul_nonneg q pt.le)).le
    have u := a (-(r*t)) (by rw [abs_neg,abs_of_nonneg (mul_nonneg q pt.le)])
    rw [show 8*(r*t)/t = 8*r by field_simp] at l
    rw [show 8*(-(r*t))/t = -(8*r) by field_simp] at u
    have zero : test 1 (probe z z t) = 0 := by linarith [abs_le.mp l,abs_le.mp u]
    have f : 0 < floorSignal B := by unfold floorSignal; positivity
    have g : 0 ≤ level B/144 := by linarith [(better B p).1]
    exact fail t pt st ((critical B z z t _ pt g 1 (by decide) (by decide) rfl).mpr
      ⟨fun h => (miss 1 h).elim,fun _ => zero⟩)
  intro h y s v
  exact NativeSlotRetuned.recover rh B y s r v q (lt_min (h.trans (bottleneck B p)) h)

#print axioms exactRange
end
end NativeSlotRetunedLimit
