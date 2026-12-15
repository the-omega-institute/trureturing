import NativeSlotThresholdOpt
namespace NativeSlotLocalOpt
open Filter Real NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotInterior NativeSlotDecoder NativeSlotRawLimit NativeSlotEndpoints NativeSlotEventual
open NativeSlotProjectedCorner (atom)
open NativeSlotDyadicRule
open scoped Topology
noncomputable section

def Good (B r : ℝ) (D : ℝ → Fin 18 → ℝ → Prop) := ∀ y h, Valid B y h →
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
    (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
    ∀ k, D t k (test k (raw t c u w)) ↔ Hit y h k

theorem interval (B r : ℝ) (D : ℝ → Fin 18 → ℝ → Prop) (g : Good B r D)
    (y h : ℝ) (v : Valid B y h) (q : 0 ≤ r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x-test 1 (probe y h t)| ≤ 8*r →
      (D t 1 x ↔ Hit y h 1) := by
  filter_upwards [g y h v,self_mem_nhdsWithin] with t ok pt
  change 0 < t at pt
  intro x hx
  let s := (x-test 1 (probe y h t))*t/8
  have l : |s| ≤ r*t := by
    unfold s
    rw [abs_div,abs_mul,abs_of_pos pt,abs_of_pos (by norm_num : (0:ℝ)<8)]
    nlinarith
  have b (a : ℝ) (i : Fin 18) : |side y h a s i-traceAt y h i a| ≤ r*t := by
    unfold side
    split <;> simpa using l
  have f := ok (full y h) (side y h t s) (side y h (-t) s)
    (by simp [mul_nonneg q pt.le]) (b t) (b (-t)) 1
  have eq : test 1 (raw t (full y h) (side y h t s) (side y h (-t) s)) = x := by
    unfold test
    rw [effect]
    unfold s test
    field_simp
    ring
  rwa [eq] at f

theorem upper (rh : RiemannHypothesis) (B r : ℝ) (n : ℕ) (lo : base n < B)
    (q : 0 ≤ r) (D : ℝ → Fin 18 → ℝ → Prop) (works : Good B r D) :
    r ≤ floorSignal (base n)/144 := by
  have pos : 0 < base n := by unfold base; positivity
  obtain ⟨z,v,miss,_⟩ := NativeSlotFiniteBend.failure rh B (pos.trans lo)
  have empty := convergence rh z z v.1 v.2.1 1
  rw [not_ne_iff.mp (mt (support z z 1).mp (miss 1)),abs_zero,zero_div] at empty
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
  have bound : 16*r ≤ floorSignal (base n)/9 + 0 := by
    apply ge_of_tendsto (c.add empty)
    filter_upwards [interval B r D works y h yh q,interval B r D works z z v q] with t f g
    let a := test 1 (probe y h t)
    let b := test 1 (probe z z t)
    change 16*r ≤ |a|+|b|
    by_contra! small
    have i : |(a+b)/2-a| ≤ 8*r := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self a,le_abs_self b,neg_le_abs a,neg_le_abs b]
    have j : |(a+b)/2-b| ≤ 8*r := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self a,le_abs_self b,neg_le_abs a,neg_le_abs b]
    exact miss 1 ((g _ j).mp ((f _ i).mpr hit))
  linarith

theorem lower (rh : RiemannHypothesis) (B r : ℝ) (n : ℕ) (lo : base n < B)
    (cap : B ≤ base n + log 2) (q : 0 ≤ r) (l : r < floorSignal (base n)/144) :
    ∃ D, Good B r D := by
  obtain ⟨T,h⟩ := (NativeSlotThresholdOpt.optimal rh B r n lo cap q).mpr l
  exact ⟨fun _ k x => T k < |x|,h⟩

#print axioms upper
#print axioms lower
end
end NativeSlotLocalOpt
