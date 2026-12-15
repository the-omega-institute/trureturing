import NativeHopfPrimeClip
import NativeHopfGap
namespace NativeHopfErase
open NativeWords NativeHopfScalar NativeHopfCanonical NativeHopfPrimeClip NativeHopfGap Filter Real
open NativeHopfOriented NativeHopfRaw NativeHopfHex NativeHopfRigidity Quaternion
open scoped Topology
noncomputable section

def obs (x : ℝ) := beam (output 1 x)

theorem atZero : Tendsto obs (𝓝 0) (𝓝 1) := by
  have h : Continuous obs := by
    unfold obs beam output H rot
    simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_mul,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,
      Quaternion.re_star]
    fun_prop
  have e : obs 0 = 1 := by
    norm_num [obs,beam,output,H,rot,spin,NativeHopfHex.sgn,axisI]
  rw [← e]
  exact h.continuousAt


def traceOne (S : Finset ℕ) := sensor S (fun _ => 1) (fun _ => 0)

theorem erase (S : Finset ℕ) :
    controlled (fun n => 1 - traceOne S n) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (noisy S (fun _ => 1) (fun _ => 0) (fun _ => 1) h).mp
    exact ⟨0,le_rfl,Eventually.of_forall fun n => by simp [gap]⟩
  intro rh
  have z : Tendsto (traceOne S) atTop (𝓝 1) := by
    have u := (raw_rate (observed S blockBase) (primeCenter S) (limit S)).1
    apply (atZero.comp u).congr'
    exact Eventually.of_forall fun n => by simp [traceOne,sensor,obs]
  obtain ⟨C,hC,h⟩ := (exactGap S (fun _ => 1) (fun _ => 0)).mpr rh
  refine ⟨C,hC,?_⟩
  filter_upwards [h,z.eventually (lt_mem_nhds zero_lt_one)] with n hn hp
  change |gap (traceOne S n)| ≤ _ at hn
  rw [gap,abs_of_pos hp,abs_sub_comm] at hn
  exact hn

def fine (u v : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n in atTop, |u n - v n| ≤ ε * windowRate n

theorem trans {u v w : ℕ → ℝ} (a : fine u v) (b : fine v w) : fine u w := by
  intro ε he
  filter_upwards [a _ (half_pos he),b _ (half_pos he)] with n i j
  linarith [abs_sub_le (u n) (v n) (w n)]

theorem center (S : Finset ℕ) : fine (remainder S) errorWindow := by
  intro ε he
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [inside S,t.eventually (eventually_ge_atTop (44000/ε))] with n h l
  change 44000/ε ≤ log n at l
  have p := (by positivity : (0:ℝ) < 44000/ε).trans_le l
  apply h.trans
  rw [windowRate,radius,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp l) p.le]

def robustOn (D : (ℕ → ℝ) → ℕ → ℝ) (S : Finset ℕ) :=
  ∀ y : ℕ → ℝ, controlled (fun n => y n - traceOne S n) → fine (D y) (remainder S)

theorem required (rh : RiemannHypothesis) (S : Finset ℕ)
    (D : (ℕ → ℝ) → ℕ → ℝ) (h : robustOn D S) :
    fine (D (fun _ => 1)) errorWindow :=
  trans (h _ ((erase S).mpr rh)) (center S)

theorem combine (u v w : ℕ → ℝ) (a : controlled (fun n => u n - v n))
    (b : controlled (fun n => v n - w n)) : controlled (fun n => u n - w n) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨D,d,k⟩ := b
  refine ⟨C+D,add_nonneg c d,?_⟩
  filter_upwards [h,k] with n i j
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add i j)

theorem characterization (rh : RiemannHypothesis) (S : Finset ℕ)
    (D : (ℕ → ℝ) → ℕ → ℝ) :
    robustOn D S ↔ ∀ y : ℕ → ℝ, controlled (fun n => y n - 1) → fine (D y) errorWindow := by
  have a := (erase S).mpr rh
  constructor
  · intro h y e
    exact trans (h y (combine y (fun _ => 1) (traceOne S) e a)) (center S)
  intro h y e
  have b : controlled (fun n => traceOne S n - 1) := by
    simpa only [controlled,abs_sub_comm (traceOne S _) 1] using a
  apply trans (h y (combine y (traceOne S) (fun _ => 1) e b))
  intro ε he
  filter_upwards [center S ε he] with n t
  rwa [abs_sub_comm]

#print axioms characterization
#print axioms erase
#print axioms required
end
end NativeHopfErase
