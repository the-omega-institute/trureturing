import NativeSlotDyadicRule
namespace NativeSlotThresholdOpt
open Filter Real NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotInterior NativeSlotDecoder NativeSlotRawLimit NativeSlotEndpoints NativeSlotEventual
open NativeSlotProjectedCorner (atom)
open NativeSlotDyadicRule
open scoped Topology
noncomputable section

def Good (B r : ℝ) (T : Vec) := ∀ y h, Valid B y h →
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
    (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
    ∀ k, T k < |test k (raw t c u w)| ↔ Hit y h k

theorem optimal (rh : RiemannHypothesis) (B r : ℝ) (n : ℕ)
    (lo : base n < B) (cap : B ≤ base n + log 2) (q : 0 ≤ r) :
    (∃ T, Good B r T) ↔ r < floorSignal (base n)/144 := by
  have pos : 0 < base n := by unfold base; positivity
  have p := pos.trans lo
  constructor
  · rintro ⟨T,works⟩
    have low : 8*r < T 1 := by
      by_contra! big
      obtain ⟨z,v,miss,fail⟩ := NativeSlotFiniteBend.failure rh B p
      have small : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < z/10 := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (by linarith [v.1] : 0 < z/10))] with t ht hu
        exact ⟨ht,hu⟩
      obtain ⟨t,ok,pt,st⟩ := ((works z z v).and small).exists
      have a (s : ℝ) (hs : |s| ≤ r*t) :
          |test 1 (probe z z t) + 8*s/t| ≤ T 1 := by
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
    let h := min (base n/2) ((B-base n)/32)
    let y := base n-h
    have hp : 0 < h := by unfold h; exact lt_min (by linarith) (by linarith)
    have yh : Valid B y h := by
      have a : h ≤ base n/2 := min_le_left _ _
      have b : h ≤ (B-base n)/32 := min_le_right _ _
      unfold y
      exact ⟨by linarith,hp,by linarith⟩
    have e : y+(↑(1 : Fin 18).val : ℝ)*h = base n := by norm_num [y]
    have mass : atom (y+(↑(1 : Fin 18).val : ℝ)*h) = floorSignal (base n) := by
      rw [e]
      exact NativeSlotScalarCode.dyadic n
    have fp : 0 < floorSignal (base n) := by unfold floorSignal; positivity
    have hit : Hit y h 1 := (support y h 1).mp (by rw [mass]; exact fp.ne')
    have c := convergence rh y h yh.1 hp 1
    rw [mass,abs_of_pos fp] at c
    have high : T 1 + 8*r ≤ floorSignal (base n)/9 := by
      apply ge_of_tendsto c
      filter_upwards [works y h yh,self_mem_nhdsWithin] with t ok pt
      change 0 < t at pt
      have l (s : ℝ) (hs : |s| ≤ 8*r) : T 1 < |test 1 (probe y h t)+s| := by
        let d := s*t/8
        have a : |d| ≤ r*t := by
          unfold d
          rw [abs_div,abs_mul,abs_of_pos pt,abs_of_pos (by norm_num : (0:ℝ)<8)]
          nlinarith
        have b (x : ℝ) (i : Fin 18) : |side y h x d i-traceAt y h i x| ≤ r*t := by
          unfold side
          split <;> simpa using a
        have f := (ok (full y h) (side y h t d) (side y h (-t) d)
          (by simp [mul_nonneg q pt.le]) (b t) (b (-t)) 1).mpr hit
        unfold test at f
        rw [effect,show 8*d/t = s by unfold d; field_simp] at f
        exact f
      exact (((decision (Hit y h 1) (test 1 (probe y h t)) (8*r) (T 1)
        (by positivity) (by linarith)).mp (fun s hs => iff_of_true (l s hs) hit)).1 hit).le
    linarith
  intro b
  exact ⟨threshold n B,(exactRange rh B r n p cap q).mpr b⟩

#print axioms optimal
end
end NativeSlotThresholdOpt
