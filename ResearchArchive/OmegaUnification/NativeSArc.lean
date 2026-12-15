import NativeCliffordEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace NativeWords
open Filter
noncomputable section

def sU (b : Bool) (r : ℝ) :=
  1/2 + (if b then 1 else -1 : ℝ)*r^2/(2*(1+r^2))
def sW (b : Bool) (r : ℝ) :=
  -(if b then 1 else -1 : ℝ)*r/(2*(1+r^2))

theorem s_circle (b : Bool) (r : ℝ) (hr : 0 ≤ r) :
    (sU b r - (if b then 3/4 else 1/4))^2 + sW b r ^ 2 = 1/16 ∧
    (if b then sW b r ≤ 0 else 0 ≤ sW b r) := by
  constructor
  · cases b <;> simp [sU,sW] <;> field_simp <;> ring
  · cases b <;> simp [sW]
    · positivity
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

def sLift (b : Bool) (r : ℝ) : Quaternion ℝ :=
  ⟨Real.sqrt (sU b r),0,Real.sqrt (1-sU b r),0⟩

theorem s_lift (b : Bool) (r : ℝ) :
    Quaternion.normSq (sLift b r) = 1 ∧ plusMass (sLift b r) = sU b r := by
  have h : 0 ≤ sU b r ∧ sU b r ≤ 1 := by
    cases b <;> unfold sU <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> field_simp <;> nlinarith
  simp [sLift,Quaternion.normSq_def',plusMass,Real.sq_sqrt h.1,
    Real.sq_sqrt (sub_nonneg.mpr h.2)]

theorem s_deficit (q : Quaternion ℝ) (b : Bool) (r : ℝ)
    (hu : Quaternion.normSq q = 1) (hp : plusMass q = sU b r) :
    16-cliffEnergy q = 256*((sU b r - 1/2)^2 + sW b r ^ 2)^2 ∧
    16-cliffEnergy q = 16*r^4/(1+r^2)^2 := by
  have hm : minusMass q = 1-sU b r := by
    rw [Quaternion.normSq_def'] at hu
    unfold plusMass at hp
    unfold minusMass
    linarith
  rw [cliff_product,hp,hm]
  cases b <;> simp [sU,sW] <;> constructor <;> field_simp <;> ring

theorem s_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) (b : ℕ → Bool) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      16-cliffEnergy (sLift (b n) (residual S k n)) ≤ C*windowRate n ^ 4) ↔
    RiemannHypothesis := by
  have h (n : ℕ) := s_lift (b n) (residual S k n)
  have he (n : ℕ) := (s_deficit _ _ _ (h n).1 (h n).2).2
  rw [← readout_iff_rh S k]
  constructor
  · rintro ⟨C,hC,hb⟩
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hb,(residual_zero S k).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn hs
    rw [he] at hn
    have hr : 0 ≤ residual S k n := le_ciInf fun _ => abs_nonneg _
    have hw : 0 ≤ windowRate n := by unfold windowRate; positivity
    have hd : (1+residual S k n ^ 2)^2 ≤ 16 :=
      (pow_le_pow_left₀ (by positivity) (show 1+residual S k n ^ 2 ≤ 4 by nlinarith) 2).trans (by norm_num)
    have hc : C ≤ (C+1)^4 := by
      nlinarith [show 0 ≤ C^3 by positivity,show 0 ≤ C^4 by positivity]
    change residual S k n ≤ _
    by_contra! hh
    have hp := pow_lt_pow_left₀ hh (by positivity) (by decide : (4:ℕ) ≠ 0)
    rw [mul_pow] at hp
    linarith [(div_le_iff₀ (by positivity)).mp hn,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ C*windowRate n ^ 4 by positivity),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ windowRate n ^ 4 by positivity)]
  · rintro ⟨C,hC,hb⟩
    refine ⟨16*C^4,by positivity,?_⟩
    filter_upwards [hb] with n hn
    rw [he]
    have hr : 0 ≤ residual S k n := le_ciInf fun _ => abs_nonneg _
    have hp := pow_le_pow_left₀ hr hn 4
    rw [mul_pow] at hp
    apply le_trans (div_le_self (by positivity) (by nlinarith [sq_nonneg (residual S k n)]))
    linarith

theorem s_speed (b : Bool) (r : ℝ) :
    deriv (sU b) r ^ 2 + deriv (sW b) r ^ 2 = (1/(2*(1+r^2)))^2 ∧
    HasDerivAt (fun t : ℝ => Real.arctan t / 2) (1/(2*(1+r^2))) r := by
  constructor
  · let a : ℝ := if b then 1 else -1
    have h := (hasDerivAt_id' r).pow 2
    have hd := (h.const_add 1).const_mul 2
    have hn : (2:ℝ)*(1+r^2) ≠ 0 := by positivity
    have hu := ((h.const_mul a).div hd hn).const_add (1/2)
    have hw := ((hasDerivAt_id' r).const_mul (-a)).div hd hn
    simp only [Pi.div_apply,Pi.pow_apply] at hu hw
    change HasDerivAt (sW b) _ r at hw
    unfold sU
    rw [hu.deriv,hw.deriv]
    cases b <;> simp [a] <;> field_simp <;> ring
  · convert (Real.hasDerivAt_arctan r).div_const 2 using 1
    field_simp

#print axioms s_speed
#print axioms s_iff_rh
#print axioms s_circle
#print axioms s_lift
#print axioms s_deficit
end
end NativeWords
