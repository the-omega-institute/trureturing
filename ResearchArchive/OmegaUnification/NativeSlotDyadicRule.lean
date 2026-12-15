import NativeSlotRetunedLimit
import NativeSlotDyadicMinimum
namespace NativeSlotDyadicRule
open Filter Real NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotInterior NativeSlotDecoder NativeSlotRawLimit NativeSlotEndpoints NativeSlotEventual
open NativeSlotProjectedCorner (atom)
open scoped Topology
noncomputable section

def base (n : ℕ) := ((n:ℝ)+1)*log 2

def threshold (n : ℕ) (B : ℝ) (k : Fin 18) :=
  if k.val = 0 ∨ k.val = 17 then floorSignal B/18 else floorSignal (base n)/18

theorem bottleneck (B : ℝ) (n : ℕ) (cap : B ≤ base n + log 2) :
    floorSignal (base n)/144 < 17*floorSignal B/1296 := by
  have j : exp ((B-base n)/2)^2 ≤ 2 := by
    rw [sq,← exp_add,add_halves]
    exact (le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp (by linarith)
  have h : exp ((B-base n)/2) < 17/9 := by nlinarith
  have w : floorSignal (base n) = exp ((B-base n)/2) * floorSignal B := by
    unfold floorSignal
    rw [← mul_assoc,← exp_add,show (B-base n)/2 + -B/2 = -base n/2 by ring]
  have pos : 0 < floorSignal B := by unfold floorSignal; positivity
  rw [w]
  linarith [mul_lt_mul_of_pos_right h pos]

def Works (n : ℕ) (B r : ℝ) := ∀ y h, Valid B y h →
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
    (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
    ∀ k, threshold n B k < |test k (raw t c u w)| ↔ Hit y h k


theorem exactRange (rh : RiemannHypothesis) (B r : ℝ) (n : ℕ) (p : 0 < B) (cap : B ≤ base n + log 2) (q : 0 ≤ r) :
    Works n B r ↔ r < floorSignal (base n)/144 := by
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
        |test 1 (probe z z t) + 8*s/t| ≤ floorSignal (base n)/18 := by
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

  intro b y h v
  have a := b.trans (bottleneck B n cap)
  have each (k : Fin 18) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (threshold n B k + radius k r < |test k (probe y h t)| ∧ Hit y h k) ∨
      (|test k (probe y h t)| + radius k r < threshold n B k ∧ ¬Hit y h k) := by
    have l := convergence rh y h v.1 v.2.1 k
    have slack : radius k r < threshold n B k := by
      unfold radius threshold
      split <;> linarith
    by_cases hit : Hit y h k
    · have lb : 2*threshold n B k ≤ |atom (y+k.val*h)|/9 := by
        have z := le_abs_self (atom (y+k.val*h))
        unfold threshold
        split
        · have i : (k.val:ℝ) ≤ 17 := by exact_mod_cast (show k.val ≤ 17 by omega)
          have h0 := v.2.1.le
          have cap := v.2.2
          have j := lower y h B k (le_trans (by gcongr) cap) hit
          linarith
        next e =>
          have i : (k.val:ℝ) < 17 := by exact_mod_cast (show k.val < 17 by omega)
          have lt : y+k.val*h < B := lt_of_lt_of_le
            (by nlinarith [v.2.1] : y+k.val*h < y+17*h) v.2.2
          have m := NativeSlotDyadicMinimum.minimum n
          have bound : floorSignal (base n) ≤ atom (y+k.val*h) := by
            change atom (base n) = floorSignal (base n) ∧ _ at m
            rw [← m.1]
            by_cases eq : y+k.val*h = base n
            · exact le_of_eq (congrArg atom eq.symm)
            exact (m.2 _ (lt.trans_le cap) hit eq).le
          linarith
      filter_upwards [l.eventually (lt_mem_nhds (show threshold n B k + radius k r <
        |atom (y+k.val*h)|/9 by linarith))] with t ht
      exact Or.inl ⟨ht,hit⟩
    rw [not_ne_iff.mp (mt (support y h k).mp hit),abs_zero,zero_div] at l
    filter_upwards [l.eventually (gt_mem_nhds (sub_pos.mpr slack))] with t ht
    exact Or.inr ⟨lt_sub_iff_add_lt.mp ht,hit⟩
  filter_upwards [eventually_all.mpr each,self_mem_nhdsWithin] with t ok pt
  intro c u w hc hu hw k
  have z := NativeSlotRetuned.perturb y h t r c u w pt hc hu hw k
  have l := abs_sub_abs_le_abs_sub (test k (raw t c u w)) (test k (probe y h t))
  have j := abs_sub_abs_le_abs_sub (test k (probe y h t)) (test k (raw t c u w))
  rw [abs_sub_comm] at j
  rcases ok k with ⟨i,hit⟩|⟨i,miss⟩
  · exact iff_of_true (by linarith) hit
  exact iff_of_false (by linarith) miss


#print axioms exactRange
end
end NativeSlotDyadicRule
