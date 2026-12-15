import NativeSlotFiniteBend
import NativeSlotSharedCenter
namespace NativeSlotRetuned
open Filter Real NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotInterior NativeSlotEndpoints NativeSlotDecoder NativeSlotEventual
open NativeSlotProjectedCorner (atom)
open scoped Topology
noncomputable section

theorem original (rh : RiemannHypothesis) (B r : ℝ) (p : 0 < B) (q : 0 ≤ r) :
    (∀ y h, Valid B y h → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, Safe B y h t r k) ↔ r < level B/144 := by
  constructor
  · intro all
    by_contra! big
    obtain ⟨z,v,_,fail⟩ := NativeSlotFiniteBend.failure rh B p
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < z/10 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by linarith [v.1] : 0 < z/10))] with t ht hu
      exact ⟨ht,hu⟩
    obtain ⟨t,ok,pt,st⟩ := ((all z z v).and small).exists
    apply fail t pt st
    intro c u w a b d
    have l := mul_le_mul_of_nonneg_right big (le_of_lt (show 0 < t from pt))
    exact ok 1 c u w (a.trans l) (fun i => (b i).trans l) (fun i => (d i).trans l)
  intro lt y h v
  filter_upwards [NativeSlotSharedCenter.recover rh B y h r p v q (by linarith)] with t ok
  exact fun k c u w a b d => ok c u w a b d k

theorem perturb (y h t r c : ℝ) (u v : Vec) (pt : 0 < t)
    (hc : |c-full y h| ≤ r*t) (hu : ∀ i, |u i-traceAt y h i t| ≤ r*t)
    (hv : ∀ i, |v i-traceAt y h i (-t)| ≤ r*t) (k : Fin 18) :
    |test k (raw t c u v) - test k (probe y h t)| ≤ radius k r := by
  unfold radius
  split
  next edge =>
    have stencilEdge : ∃ i j : Fin 18, i ≠ k ∧ j ≠ k ∧ ∀ v : Vec,
        test k v = v j + (v i - 16*v k)/17 := by
      rcases edge with e|e
      · rw [show k = 0 from Fin.ext e]
        refine ⟨17,1,by decide,by decide,?_⟩
        intro v
        norm_num [test,delta,extend]
        ring
      rw [show k = 17 from Fin.ext e]
      refine ⟨0,16,by decide,by decide,?_⟩
      intro v
      norm_num [test,delta,extend]
      ring
    obtain ⟨i,j,hi,hj,e⟩ := stencilEdge
    let w := fun m => u m - traceAt y h m t + (v m - traceAt y h m (-t))
    have l (m) : |w m| ≤ 2*(r*t) := by
      unfold w
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (hu m),abs_le.mp (hv m)]
    have g : test k (raw t c u v) - test k (probe y h t) =
        (17*w j + w i - 16*w k - 4*(c-full y h))/17/t := by
      rw [e,e]
      simp only [raw,NativeSlotRawProbe.identity,w]
      ring
    rw [g,abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
    constructor <;> linarith [abs_le.mp (l i),abs_le.mp (l k),abs_le.mp (l j),abs_le.mp hc]
  next inner =>
    obtain ⟨i,j,_,_,e⟩ := stencil k (by omega) (by omega)
    let w := fun m => u m - traceAt y h m t + (v m - traceAt y h m (-t))
    have l (m) : |w m| ≤ 2*(r*t) := by
      unfold w
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (hu m),abs_le.mp (hv m)]
    have g : test k (raw t c u v) - test k (probe y h t) = (w i - 2*w k + w j)/t := by
      rw [e,e]
      simp only [raw,NativeSlotRawProbe.identity,w]
      ring
    rw [g,abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
    constructor <;> linarith [abs_le.mp (l i),abs_le.mp (l k),abs_le.mp (l j)]

def threshold (B : ℝ) (k : Fin 18) :=
  if k.val = 0 ∨ k.val = 17 then floorSignal B/18 else floorSignal (cut B)/18

def ceiling (B : ℝ) := min (17*floorSignal B/1296) (floorSignal (cut B)/144)

theorem larger (B : ℝ) (p : 0 < B) : level B/144 < ceiling B := by
  obtain ⟨_,a,b⟩ := better B p
  have f : 0 < floorSignal B := by unfold floorSignal; positivity
  exact lt_min (by linarith) (by linarith)

theorem recover (rh : RiemannHypothesis) (B y h r : ℝ)
    (v : Valid B y h) (_q : 0 ≤ r) (m : r < ceiling B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
      (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
      ∀ k, threshold B k < |test k (raw t c u w)| ↔ Hit y h k := by
  obtain ⟨a,b⟩ := lt_min_iff.mp m
  have each (k : Fin 18) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (threshold B k + radius k r < |test k (probe y h t)| ∧ Hit y h k) ∨
      (|test k (probe y h t)| + radius k r < threshold B k ∧ ¬Hit y h k) := by
    have l := convergence rh y h v.1 v.2.1 k
    have slack : radius k r < threshold B k := by
      unfold radius threshold
      split <;> linarith
    by_cases hit : Hit y h k
    · have lb : 2*threshold B k ≤ |atom (y+k.val*h)|/9 := by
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
          linarith [lower y h _ k (integerCap y h B k hit lt) hit]
      filter_upwards [l.eventually (lt_mem_nhds (show threshold B k + radius k r <
        |atom (y+k.val*h)|/9 by linarith))] with t ht
      exact Or.inl ⟨ht,hit⟩
    rw [not_ne_iff.mp (mt (support y h k).mp hit),abs_zero,zero_div] at l
    filter_upwards [l.eventually (gt_mem_nhds (sub_pos.mpr slack))] with t ht
    exact Or.inr ⟨lt_sub_iff_add_lt.mp ht,hit⟩
  filter_upwards [eventually_all.mpr each,self_mem_nhdsWithin] with t ok pt
  intro c u w hc hu hw k
  have z := perturb y h t r c u w pt hc hu hw k
  have l := abs_sub_abs_le_abs_sub (test k (raw t c u w)) (test k (probe y h t))
  have j := abs_sub_abs_le_abs_sub (test k (probe y h t)) (test k (raw t c u w))
  rw [abs_sub_comm] at j
  rcases ok k with ⟨i,hit⟩|⟨i,miss⟩
  · exact iff_of_true (by linarith) hit
  exact iff_of_false (by linarith) miss

#print axioms original
#print axioms larger
#print axioms recover
end
end NativeSlotRetuned
