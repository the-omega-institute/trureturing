/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/ActualCompanionDual
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/ActualCompanionDual
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: The actual calibrated physical residual supplies the constant-normalized Fourier dual debt without twirling. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.ActualCompanionDual
abbrev F := Fin 4
abbrev Mat := F → F → ℂ
noncomputable def root : F → ℂ := ![1,Complex.I,-1,-Complex.I]
noncomputable def mode (k i : F) : ℂ := root (k*i)
noncomputable def source (b : ℝ) (i j : F) : ℂ :=
  (1-b:ℝ) + (b:ℂ)*mode 1 i*conj (mode 1 j)
noncomputable def calibrated (b t : ℝ) (C : Mat) (i j : F) : ℂ :=
  2*source b i j^2*C i j - (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)
noncomputable def diagReadout (C : Mat) (k : F) : ℝ :=
  (∑ i:F, ∑ j:F, conj (mode k i)*C i j*mode k j).re / 4
noncomputable def weight (C : Mat) (k : F) : ℝ := diagReadout C k / 4
noncomputable def v (b : ℝ) (x : F → ℝ) (k : F) : ℝ :=
   (1-b)^2*x k + 2*(1-b)*b*x (k-1) + b^2*x (k-2)
def sc (b : ℝ) : ℝ := (1-b)*(2*b^3+2*b^2-3*b+1)
def ll (b : ℝ) : ℝ := (1-b)^2*((1-2*b)^2+2*b^2)
def mm (b : ℝ) : ℝ := (1-2*b)^3
def nn (b : ℝ) : ℝ := (1-2*b)^2*(2*b^2-2*b+1)^2
def opt (b : ℝ) : ℝ := -(32*b^6-96*b^5+148*b^4-136*b^3+68*b^2-16*b+1)
noncomputable def threshold (b : ℝ) : ℝ := opt b/(4*sc b)

set_option maxHeartbeats 2000000 in
theorem literal_calibrated_diagonal (b t : ℝ) (C : Mat) (k : F) :
    diagReadout (calibrated b t C) k =
       8*v b (weight C) k - 1 - (if k=0 then 4*(1-t) else 0) := by
  fin_cases k <;>
    norm_num [diagReadout, calibrated, source, root, mode, v, weight, Fin.sum_univ_four,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,pow_two] <;> ring

set_option maxHeartbeats 2000000 in
theorem literal_trace (C : Mat) :
    (∑ k:F, diagReadout C k) = ∑ i:F,(C i i).re := by
  norm_num [diagReadout, root, mode, Fin.sum_univ_four,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im] <;> ring

theorem actual_dual_scaled (b t : ℝ) (C : Mat) (hunit : ∀ i, C i i=1) :
    4*t*sc b-opt b = sc b*diagReadout (calibrated b t C) 0 +
      ll b*diagReadout (calibrated b t C) 2 + mm b*diagReadout (calibrated b t C) 3 +
      8*nn b*weight C 1 := by
  have hb : ∑ i:F, diagReadout C i = 4 := by
    rw [literal_trace]; simp [hunit]
  have hsum : (∑ i:F, weight C i)=1 := by
    unfold weight
    simp only [Fin.sum_univ_four] at hb ⊢
    linarith
  rw [literal_calibrated_diagonal, literal_calibrated_diagonal, literal_calibrated_diagonal]
  simp only [Fin.sum_univ_four] at hsum
  unfold sc opt ll mm nn v
  simp only [show (0-1:F)=3 by decide,show (0-2:F)=2 by decide,
    show (2-1:F)=1 by decide,show (2-2:F)=0 by decide,
    show (3-1:F)=2 by decide,show (3-2:F)=1 by decide,
    show (2:F)≠0 by decide,show (3:F)≠0 by decide, ↓reduceIte]
  linear_combination (-8*(1-b)^2*(4*b^4-4*b^3+6*b^2-4*b+1))*hsum

noncomputable def debt (b : ℝ) (C : Mat) : ℝ := 8*nn b*weight C 1
theorem actual_dual_readout (b t : ℝ) (C : Mat) (hunit : ∀ i,C i i=1)
    (hp : 0 ≤ diagReadout C 1) (hsc : 0 < sc b) :
    0≤debt b C ∧
    4*(t-threshold b)*sc b = sc b*diagReadout (calibrated b t C) 0 +
      ll b*diagReadout (calibrated b t C) 2 + mm b*diagReadout (calibrated b t C) 3 + debt b C := by
  have hx : 0≤weight C 1 := div_nonneg hp (by norm_num)
  refine ⟨?_,?_⟩
  · unfold debt nn
    positivity
  · unfold threshold debt
    have hs : sc b ≠ 0 := ne_of_gt hsc
    have hcancel : 4*(t-opt b/(4*sc b))*sc b = 4*t*sc b-opt b := by field_simp
    rw [hcancel,actual_dual_scaled b t C hunit]

#print axioms literal_calibrated_diagonal
#print axioms literal_trace
#print axioms actual_dual_scaled
#print axioms actual_dual_readout
noncomputable def fv (z : F → ℂ) (i : F) : ℂ :=
  (1/2 : ℂ) * ∑ j:F, conj (mode i j)*z j
noncomputable def lf (C : Mat) (i j : F) : ℂ := fv (fun k=> C k j) i
noncomputable def forward (C : Mat) (i j : F) : ℂ :=
  conj (fv (fun k=>conj (lf C i k)) j)
noncomputable def direct (C : Mat) (i j : F) : ℂ :=
  (1/4 : ℂ) * ∑ k:F,∑ l:F,conj (mode i k)*C k l*mode j l
theorem actual_transform (C : Mat) (i j : F) :
    forward C i j = direct C i j := by
  simp only [forward,fv,lf,direct, map_mul,map_sum, starRingEnd_self_apply]
  simp only [Fin.sum_univ_four]
  rw [show conj (1/2:ℂ) = (1/2:ℂ) by norm_num [Complex.conj_ofNat]]
  ring
theorem actual_diag_identification (C : Mat) (i : F) :
    (forward C i i).re=diagReadout C i := by
  rw [actual_transform]
  simp only [direct,diagReadout]
  rw [show (1/4:ℂ)=((1/4:ℝ):ℂ) by norm_num,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

def pp (b : ℝ) := 2*(1-b)*(-4*b^3+12*b^2-10*b+3)
def yy (b : ℝ) := (1-2*b)^2*(1+2*b-2*b^2)
def zz (b : ℝ) := -16*b^4+16*b^3+2*b^2-4*b+1
noncomputable def ref (b : ℝ) (i j : F) : ℂ :=
  ((pp b:ℝ):ℂ)/(8*(sc b:ℂ)) +
  ((yy b:ℝ):ℂ)/(8*(sc b:ℂ))*mode 2 i*conj (mode 2 j) +
  ((zz b:ℝ):ℂ)/(8*(sc b:ℂ))*mode 3 i*conj (mode 3 j)
set_option maxHeartbeats 3000000 in
theorem literal_reference_calibration (b : ℝ) (h : sc b ≠ 0) (i j : F) :
    calibrated b (threshold b) (ref b) i j =
      (threshold b:ℂ)*mode 1 i*conj (mode 1 j) := by
  fin_cases i <;> fin_cases j <;>
  norm_num [calibrated,source,ref,threshold,root,mode,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] <;>
  have h' : (sc b:ℂ) ≠ 0 := by exact_mod_cast h
  all_goals field_simp [h'] <;> push_cast <;> simp only [pp,yy,zz,opt,sc] <;> push_cast <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem original_entry_error (b t : ℝ) (C : Mat) (h : sc b ≠ 0) (i j : F) :
    2*source b i j^2*(C i j-ref b i j) =
      calibrated b t C i j - (threshold b:ℂ)*mode 1 i*conj (mode 1 j)
      - ((t-threshold b:ℝ):ℂ) := by
  rw [← literal_reference_calibration b h i j]
  simp only [calibrated,Complex.ofReal_sub]
  ring

#print axioms actual_diag_identification
#print axioms literal_reference_calibration
#print axioms original_entry_error
set_option maxHeartbeats 3000000 in
theorem original_transform_error (b t : ℝ) (C : Mat) (h : sc b ≠ 0) (i j : F) :
    forward (fun k l=>2*source b k l^2*(C k l-ref b k l)) i j =
      forward (calibrated b t C) i j -
      (if i=1 ∧ j=1 then (4:ℂ)*(threshold b:ℂ) else 0) -
      (if i=0 ∧ j=0 then (4:ℂ)*((t-threshold b:ℝ):ℂ) else 0) := by
  have hfun : (fun k l=>2*source b k l^2*(C k l-ref b k l)) =
    fun k l => calibrated b t C k l - (threshold b:ℂ)*mode 1 k*conj (mode 1 l)
      - ((t-threshold b:ℝ):ℂ) := by
    funext k l
    exact original_entry_error b t C h k l
  simp only [hfun,actual_transform,direct]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_four,mode,root] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

#print axioms original_transform_error
end D5.S3.Quantum.Recovery.ProjectiveTwist.ActualCompanionDual
