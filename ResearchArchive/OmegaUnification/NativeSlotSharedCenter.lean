import NativeSlotRawProbe
namespace NativeSlotSharedCenter
open Real Filter NativeSlotCycle NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotEighteen NativeSlotIsolatedHit NativeSlotRobustHit
open NativeSlotDirect NativeSlotDecoder NativeSlotScalarCode NativeSlotDirectRadius
open NativeSlotFiniteProbe NativeSlotRawProbe NativeSlotHeightLaw NativeSlotIntegerGain
open scoped Topology
noncomputable section

theorem shift (x z : Vec) (c : ℝ) (eq : ∀ i, x i = z i+c) (k : Fin 18) :
    delta (extend x) k = delta (extend z) k +
      (if k.val = 0 ∨ k.val = 17 then 2*c/17 else 0) := by
  fin_cases k <;> norm_num [delta,extend,eq] <;> ring

theorem first (w : ℝ → ℝ) (e : ℝ) (pad : padded w)
    (b : ∀ i : Fin 18, |w i.val| ≤ e) : |delta w 0| ≤ 2*e := by
  have a := abs_le.mp (b 0)
  have c := abs_le.mp (b 1)
  have d := abs_le.mp (b 17)
  norm_num [delta] at a c d ⊢
  rw [pad.1,abs_le]
  constructor <;> linarith

theorem shifted (x z : Vec) (c y h B e : ℝ) (eq : ∀ i, x i = z i+c)
    (hc : |c| ≤ e) (b : ‖z-readings y h‖ ≤ e) (q : 0 < h) (cap : y+17*h ≤ B)
    (posB : 0 < B) (prec : 72*e ≤ level B) (k : Fin 18) :
    Hit y h k ↔ rule B x k := by
  obtain ⟨_,gain,bound⟩ := better B posB
  let w := fun t => extend z t - scan y h t
  have r : padded w := by
    unfold padded w
    rw [(pad z).1,(pad z).2,(edge y h).1,(edge y h).2]
    constructor <;> ring
  have obs (i : Fin 18) : |w i.val| ≤ e := by
    unfold w
    rw [sample]
    simpa only [Pi.sub_apply,Real.norm_eq_abs,readings] using
      (norm_le_pi_norm (z-readings y h) i).trans b
  have err : delta (extend x) k - delta (scan y h) k =
      delta w k + (if k.val = 0 ∨ k.val = 17 then 2*c/17 else 0) := by
    rw [shift x z c eq]
    unfold delta w
    ring
  have ep := (abs_nonneg _).trans hc
  have t : |delta (extend x) k - delta (scan y h) k| ≤ 4*e := by
    rw [err]
    split
    next f =>
      have l : |delta w k| ≤ 2*e := by
        rcases f with f|f
        · rw [show k = 0 from Fin.ext f]
          exact first w e r obs
        rw [show k = 17 from Fin.ext f]
        exact last w e r obs
      rw [abs_le]
      constructor <;> linarith [abs_le.mp l,abs_le.mp hc]
    next => simpa using noise w e r obs k
  unfold rule
  have n := abs_sub_abs_le_abs_sub (delta (extend x) k) (delta (scan y h) k)
  have u := abs_sub_abs_le_abs_sub (delta (scan y h) k) (delta (extend x) k)
  rw [abs_sub_comm (delta (scan y h) k)] at u
  have d : delta (scan y h) k = atom (y+k.val*h)*alt k / 9 := isolate y h k
  constructor
  · intro a
    have i : (k.val:ℝ) ≤ 17 := by exact_mod_cast (show k.val ≤ 17 by omega)
    have j := lower y h B k (le_trans (by gcongr) cap) a
    have wu := u.trans t
    have strict : level B < atom (y+k.val*h) ∨
        |delta (scan y h) k| - |delta (extend x) k| ≤ 36*e/17 := by
      by_cases f : k.val = 17
      · right
        have eq : k = 17 := Fin.ext f
        apply u.trans
        rw [err,eq,ite_eq_left (by decide : (17:Fin 18).val = 0 ∨ (17:Fin 18).val = 17)]
        rw [abs_le]
        constructor <;> linarith [abs_le.mp (last w e r obs),abs_le.mp hc]
      left
      have ii : (k.val:ℝ) < 17 := by exact_mod_cast (show k.val < 17 by omega)
      have lt : y+k.val*h < B := lt_of_lt_of_le (by nlinarith) cap
      exact gain.trans_le (lower y h _ k (integerCap y h B k a lt) a)
    rw [d,abs_div,abs_mul,show |alt k| = 1 by simp [alt,abs_pow],mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<9)] at wu strict
    have pos : 0 < floorSignal B := by unfold floorSignal; positivity
    rcases strict with f|f <;> linarith [le_abs_self (atom (y+k.val*h))]
  intro a
  by_contra z
  have w := n.trans t
  rw [d,not_ne_iff.mp (mt (support y h k).mp z),zero_mul,zero_div,abs_zero] at w
  linarith



theorem recover (rh : RiemannHypothesis) (B y h r : ℝ) (p : 0 < B)
    (w : Valid B y h) (q : 0 ≤ r) (m : 2*r < level B/72) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u v : Vec), |c-full y h| ≤ r*t →
      (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |v i-traceAt y h i (-t)| ≤ r*t) →
      ∀ k, rule B (NativeSlotRawProbe.raw t c u v) k ↔ Hit y h k := by
  filter_upwards [Metric.tendsto_nhds.mp (limit rh y h w.1 w.2.1) _ (sub_pos.mpr m),
    self_mem_nhdsWithin] with t ht pt
  change 0 < t at pt
  intro c u v a b d k
  let z := NativeSlotRawProbe.raw t (full y h) u v
  let C := 2*(full y h-c)/t
  have eq (i) : NativeSlotRawProbe.raw t c u v i = z i+C := by unfold z C NativeSlotRawProbe.raw; ring
  have hc : |C| ≤ 2*r := by
    unfold C
    rw [abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
    constructor <;> linarith [abs_le.mp a]
  have l : ‖z-probe y h t‖ ≤ 2*r := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*r)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,NativeSlotRawProbe.identity]
    unfold z NativeSlotRawProbe.raw
    rw [← sub_div,abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
    constructor <;> linarith [abs_le.mp (b i),abs_le.mp (d i)]
  have tri := dist_triangle z (probe y h t) (readings y h)
  simp only [dist_eq_norm] at ht tri
  exact (shifted _ z C y h B (level B/72) eq (hc.trans m.le) (by linarith)
    w.2.1 w.2.2 p (by linarith) k).symm

#print axioms shift
#print axioms recover
end
end NativeSlotSharedCenter
