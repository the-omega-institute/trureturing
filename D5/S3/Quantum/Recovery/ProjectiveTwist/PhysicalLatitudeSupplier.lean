/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier
   mirror-E: none(waiver:fixed-four-record-physical-Fourier-supplier)
   anchors: []
   utility: none
   digest: Literal cyclic source and arbitrary physical companion supply the normalized Fourier constraints without a circulant assumption or rank preservation. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace RTPhysicalLatitude
abbrev F := Fin 4
abbrev Mat := F → F → ℂ
local notation "cc" => starRingEnd ℂ

def gramTest (C : Mat) (z : F → ℂ) : ℂ :=
  ∑ i, ∑ j, cc (z i) * C i j * z j
def Positive (C : Mat) : Prop := ∀ z, 0 ≤ (gramTest C z).re
def Hermitian (C : Mat) : Prop := ∀ i j, C j i = cc (C i j)
noncomputable def twirl (C : Mat) : Mat :=
  fun i j => (1/4 : ℂ) * ∑ s : F, C (s+i) (s+j)

private theorem re_sum {ι : Type} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  exact map_sum Complex.reAddGroupHom f _

private theorem shifted_test (C : Mat) (z : F → ℂ) (s : F) :
    gramTest (fun i j => C (s+i) (s+j)) z =
      gramTest C (fun i => z (i-s)) := by
  unfold gramTest
  symm
  rw [← Equiv.sum_comp (Equiv.addLeft s)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addLeft s)]
  change (∑ j:F, cc (z (s+i-s)) * C (s+i) (s+j) * z (s+j-s)) = _
  have h (i : F) : s+i-s=i := by rw [add_comm s,add_sub_cancel_right]
  simp only [h]

private theorem twirl_test (C : Mat) (z : F → ℂ) :
    gramTest (twirl C) z = (1/4:ℂ) * ∑ s:F, gramTest (fun i j => C (s+i) (s+j)) z := by
  unfold gramTest twirl
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i:F, ∑ s:F, ∑ j:F, cc (z i) * ((1/4:ℂ) * C (s+i) (s+j)) * z j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm (s := (Finset.univ : Finset F)) (t := (Finset.univ : Finset F))
        (f := fun j s : F => cc (z i) * ((1/4:ℂ) * C (s+i) (s+j)) * z j)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem physical_twirl (C : Mat) (hh : Hermitian C) (hp : Positive C)
    (hd : ∀ i, C i i = 1) :
    Hermitian (twirl C) ∧ Positive (twirl C) ∧ (∀ i, twirl C i i=1) ∧
    (∀ s i j, twirl C (s+i) (s+j) = twirl C i j) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold twirl
    simp only [map_mul,map_sum, map_div₀,map_one,map_ofNat]
    congr 1
    exact Finset.sum_congr rfl (fun s _ => hh (s+i) (s+j))
  · intro z
    rw [twirl_test, Complex.mul_re, re_sum]
    norm_num
    exact Finset.sum_nonneg fun s _ => by rw [shifted_test]; exact hp _
  · intro i
    norm_num [twirl,hd,Finset.sum_const,Finset.card_univ]
  · intro s i j
    unfold twirl
    congr 1
    simp only [← add_assoc]
    exact Equiv.sum_comp (Equiv.addRight s) (fun k => C (k+i) (k+j))

noncomputable def root : F → ℂ := ![1,Complex.I,-1,-Complex.I]
noncomputable def mode (k : F) (i : F) : ℂ := root (k*i)
noncomputable def modeWeight (C : Mat) (k : F) : ℝ := (gramTest C (mode k)).re/16


private theorem root_add (i j : F) : root (i+j)=root i*root j := by
  fin_cases i <;> fin_cases j <;> norm_num [root, Complex.I_mul_I]

private theorem root_conj (i : F) : cc (root i)=root (-i) := by
  fin_cases i <;> norm_num [root, Complex.conj_I]

private theorem chars_orth (i j : F) :
    (∑ k:F, cc (mode k i) * mode k j) = (if i=j then 4 else 0 : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, mode,root,Complex.conj_I,Complex.I_mul_I]

private theorem weights_sum (C : Mat) (hd : ∀ i, C i i=1) :
    ∑ k:F, modeWeight C k = 1 := by
  have h : (∑ k:F, gramTest C (mode k)) = 16 := by
    unfold gramTest
    rw [Finset.sum_comm]
    calc
      _ = ∑ i:F, ∑ j:F, C i j * (∑ k:F, cc (mode k i)*mode k j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [chars_orth,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
        norm_num [hd,Finset.sum_const,Finset.card_univ]
  have hh := congrArg Complex.re h
  rw [re_sum] at hh
  unfold modeWeight
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  norm_num at hh ⊢
  linarith only [hh]

noncomputable def sourceGram (b : ℝ) : Mat :=
  fun i j => (1-b:ℝ) + (b:ℂ) * mode 1 i * cc (mode 1 j)

noncomputable def sourceSpinor (b : ℝ) (i : F) : ℂ × ℂ :=
  ((Real.sqrt (1-b):ℝ), (Real.sqrt b:ℝ) * mode 1 i)

theorem source_literal (b : ℝ) (h₀ : 0≤b) (h₁ : b≤1) (i j : F) :
    (sourceSpinor b i).1*cc (sourceSpinor b j).1 +
      (sourceSpinor b i).2*cc (sourceSpinor b j).2 = sourceGram b i j := by
  have hA : ((Real.sqrt (1-b):ℝ):ℂ)*((Real.sqrt (1-b):ℝ):ℂ) = ((1-b:ℝ):ℂ) := by
    rw [←Complex.ofReal_mul, ←sq,Real.sq_sqrt (sub_nonneg.mpr h₁)]
  have hB : ((Real.sqrt b:ℝ):ℂ)*((Real.sqrt b:ℝ):ℂ) = (b:ℂ) := by
    rw [←Complex.ofReal_mul, ←sq,Real.sq_sqrt h₀]
  unfold sourceSpinor sourceGram
  simp only [map_mul,Complex.conj_ofReal]
  linear_combination hA + (mode 1 i * cc (mode 1 j))*hB

noncomputable def sourceSquaredCompanion (b : ℝ) (C : Mat) : Mat :=
  fun i j => sourceGram b i j ^ 2 * C i j

noncomputable def calibrated (b t : ℝ) (C : Mat) : Mat :=
  fun i j => 2 * sourceSquaredCompanion b C i j -
    (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)

private theorem mode_sub_conj (k i : F) : cc (mode k i) = mode (-k) i := by
  simp [mode,root_conj,neg_mul]

private theorem mode_add (k l i : F) : mode (k+l) i=mode k i * mode l i := by
  simp [mode,add_mul,root_add]

private theorem mode_product (k i : F) : mode k i * mode (-k) i = 1 := by
  rw [← mode_add,add_neg_cancel]
  simp [mode,root]

private theorem mode_zero (i : F) : mode 0 i=1 := by simp [mode,root]

private theorem mode_twist (l : F) (C : Mat) (k : F) :
    gramTest (fun i j => (mode l i * cc (mode l j))*C i j) (mode k) =
      gramTest C (mode (k-l)) := by
  unfold gramTest
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_eq_add_neg, mode_add k (-l) i, mode_add k (-l) j, map_mul,
     mode_sub_conj (-l) i, neg_neg, ←mode_sub_conj l j]
  ring

private theorem gram_action (b : ℝ) (C : Mat) (k : F) :
    gramTest (sourceSquaredCompanion b C) (mode k) =
     ((1-b:ℝ):ℂ)^2 * gramTest C (mode k) +
       (2:ℂ)*((1-b:ℝ):ℂ)*(b:ℂ) * gramTest C (mode (k-1)) +
       (b:ℂ)^2 * gramTest C (mode (k-2)) := by
  rw [←mode_twist (1:F) C k,←mode_twist (2:F) C k]
  have e (i : F) : mode 2 i = mode 1 i * mode 1 i := mode_add 1 1 i
  simp only [gramTest,sourceSquaredCompanion,sourceGram,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [e i,e j,map_mul]
  ring


private theorem test_sub (C D : Mat) (z : F → ℂ) :
    gramTest (fun i j => C i j-D i j) z = gramTest C z-gramTest D z := by
  simp only [gramTest,mul_sub,sub_mul,Finset.sum_sub_distrib]

private theorem test_scale (a : ℂ) (C : Mat) (z : F → ℂ) :
    gramTest (fun i j => a*C i j) z = a*gramTest C z := by
  simp only [gramTest,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem test_ident (k : F) :
    gramTest (fun i j => if i=j then 1 else 0) (mode k) = 4 := by
  unfold gramTest
  have h (i : F) : cc (mode k i) * mode k i = 1 := by
    rw [mode_sub_conj,mul_comm,mode_product]
  simp only [mul_ite, mul_zero, ite_mul, mul_one, zero_mul,Finset.sum_ite_eq, h]
  norm_num [Finset.sum_const,Finset.card_univ]

private theorem chars_sum (k : F) :
    (∑ i:F, mode k i) = (if k=0 then 4 else 0 : ℂ) := by
  fin_cases k <;> norm_num [Fin.sum_univ_succ, mode,root]

private theorem test_const (k : F) (a : ℂ) :
    gramTest (fun _ _ => a) (mode k) = (if k=0 then 16*a else 0 : ℂ) := by
  unfold gramTest
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,←Finset.sum_mul,←map_sum]
  rw [chars_sum]
  by_cases h:k=0
  · norm_num [h, map_ofNat]; ring
  · simp [h]

private theorem phase_action (b t : ℝ) (C : Mat) (k : F) :
    gramTest (calibrated b t C) (mode k) =
      2*gramTest (sourceSquaredCompanion b C) (mode k)-4-
        (if k=0 then 16*((1-t:ℝ):ℂ) else 0) := by
  unfold calibrated
  rw [test_sub,test_sub,test_scale,test_ident,test_const]

noncomputable def physicalMode (b : ℝ) (x : F → ℝ) (k : F) : ℝ :=
  (1-b)^2*x k + 2*(1-b)*b*x (k-1) + b^2*x (k-2)

private theorem phase_re (b t : ℝ) (C : Mat) (k : F) :
    (gramTest (calibrated b t C) (mode k)).re =
     32*physicalMode b (modeWeight C) k - 4 - (if k=0 then 16*(1-t) else 0) := by
  rw [phase_action,gram_action]
  unfold modeWeight physicalMode
  by_cases h:k=0 <;> simp only [h, ↓reduceIte,Complex.add_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
       pow_two,zero_mul,mul_zero,sub_zero,add_zero] <;> norm_num <;> ring

/-- The physical calibrated matrix supplies the exact four scalar latitude constraints
without presuming that the arbitrary companion was circulant or that averaging
preserves its rank. The Fourier weights are actual quadratic forms of that matrix. -/
theorem physical_matrix_supplies_latitude (b t : ℝ) (C : Mat)
    (hp : Positive C) (hd : ∀ i,C i i=1) (hc : Positive (calibrated b t C)) :
    let x := modeWeight C
    (∀ k, 0≤x k) ∧ (∑ k:F,x k)=1 ∧
      5/4 - 2*physicalMode b x 0 ≤ t ∧
      1/8 ≤ physicalMode b x 1 ∧ 1/8 ≤ physicalMode b x 2 ∧ 1/8 ≤ physicalMode b x 3 := by
  refine ⟨fun k => div_nonneg (hp (mode k)) (by norm_num), weights_sum C hd, ?_, ?_, ?_, ?_⟩
  · have h := hc (mode 0)
    rw [phase_re] at h
    norm_num at h
    linarith
  · have h := hc (mode 1)
    rw [phase_re] at h
    norm_num at h
    linarith
  · have h := hc (mode 2)
    rw [phase_re] at h
    norm_num at h
    linarith
  · have h := hc (mode 3)
    rw [phase_re] at h
    norm_num at h
    linarith

private theorem mode_shift (k i s : F) :
    mode k (i-s) = mode k (-s) * mode k i := by
  rw [sub_eq_add_neg]
  simp only [mode,mul_add,root_add,mul_comm]

private theorem test_global_phase (C : Mat) (z : F → ℂ) (a : ℂ)
    (ha : a*cc a=1) :
    gramTest C (fun i => a*z i) = gramTest C z := by
  unfold gramTest
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  calc
    _ = (a*cc a)*(cc (z i)*C i j*z j) := by ring
    _ = _ := by rw [ha,one_mul]

theorem twirl_preserves_physical_weights (C : Mat) (k : F) :
    modeWeight (twirl C) k = modeWeight C k := by
  unfold modeWeight
  rw [twirl_test]
  have e (s : F) : gramTest (fun i j => C (s+i) (s+j)) (mode k)=gramTest C (mode k) := by
    rw [shifted_test]
    simp_rw [mode_shift k]
    apply test_global_phase
    rw [mode_sub_conj, mode_product]
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 2
  ring

private theorem mode_shift_add (k s i : F) :
    mode k (s+i)=mode k s*mode k i := by
  simp only [mode,mul_add,root_add]

private theorem source_shift (b : ℝ) (s i j : F) :
    sourceGram b (s+i) (s+j)=sourceGram b i j := by
  have h : mode 1 s * cc (mode 1 s)=1 := by rw [mode_sub_conj,mode_product]
  unfold sourceGram
  rw [mode_shift_add 1 s i,mode_shift_add 1 s j,map_mul]
  linear_combination (↑b * mode 1 i * cc (mode 1 j))*h

theorem calibrated_twirl (b t : ℝ) (C : Mat) :
    twirl (calibrated b t C) = calibrated b t (twirl C) := by
  ext i j
  have h (s:F) : (if s+i=s+j then 1 else 0 : ℂ) = (if i=j then 1 else 0 : ℂ) := by
    simp only [add_left_cancel_iff]
  simp only [twirl,calibrated,sourceSquaredCompanion,source_shift,h,Finset.sum_sub_distrib]
  simp only [←mul_assoc,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring


private theorem test_is_real (C : Mat) (hh : Hermitian C) (u : F → ℂ) :
    (↑(gramTest C u).re : ℂ) = gramTest C u := by
  apply Complex.conj_eq_iff_re.mp
  unfold gramTest
  simp only [map_sum,map_mul,Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←hh j i]
  ring

private theorem circ_entry (C : Mat) (hs : ∀ s i j, C (s+i) (s+j)=C i j) (i j : F) :
    C i j=C 0 (j-i) := by
  have h := hs (-i) i j
  rw [neg_add_cancel,add_comm (-i) j,←sub_eq_add_neg] at h
  exact h.symm

private theorem circ_test (C : Mat) (hs : ∀ s i j, C (s+i) (s+j)=C i j) (k : F) :
    gramTest C (mode k)=4 * ∑ d:F, C 0 d * mode k d := by
  unfold gramTest
  have H (i : F) : (∑ j:F, cc (mode k i) * C i j * mode k j) =
      ∑ d:F, C 0 d * mode k d := by
    rw [←Equiv.sum_comp (Equiv.addLeft i)]
    apply Finset.sum_congr rfl
    intro d _
    change cc (mode k i) * C i (i+d) * mode k (i+d) = _
    have hi : C i (i+d)=C 0 d := by simpa only [add_zero] using hs i 0 d
    rw [hi,mode_shift_add]
    calc
      _ = (mode k i * cc (mode k i))*(C 0 d * mode k d) := by ring
      _ = _ := by rw [mode_sub_conj,mode_product,one_mul]
  simp_rw [H]
  norm_num [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem circ_modes (C : Mat) (hh : Hermitian C)
    (hs : ∀ s i j,C (s+i) (s+j)=C i j) (i j : F) :
    C i j=∑ k:F, (modeWeight C k:ℂ) * mode k i * cc (mode k j) := by
  have w (k : F) : (modeWeight C k:ℂ) =
      (1/4:ℂ) * ∑ d:F, C 0 d * mode k d := by
    unfold modeWeight
    rw [Complex.ofReal_div, test_is_real C hh, circ_test C hs]
    norm_num
    ring
  have ch (k : F) : mode k i * cc (mode k j) = cc (mode k (j-i)) := by
    rw [mode_shift k j i, map_mul, mode_sub_conj k (-i)]
    simp only [mode,neg_mul,mul_neg,neg_neg]
  rw [circ_entry C hs i j]
  simp_rw [w,mul_assoc, ch]
  simp only [Finset.sum_mul, ←Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  calc
    _ = (1/4:ℂ) * ∑ d:F, C 0 d * (∑ k:F, cc (mode k (j-i))*mode k d) := by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [chars_orth,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      ring

/-- Exact Fourier decomposition of the cyclically averaged literal companion.
These nonnegative weights are also calculated directly from the unaveraged
matrix, so there is no assumption that averaging preserves its rank. -/
theorem twirl_physical_fourier (C : Mat) (hh : Hermitian C) (hp : Positive C)
    (hd : ∀ i,C i i=1) :
    (∀ k, 0≤modeWeight C k) ∧ (∑ k:F,modeWeight C k)=1 ∧
    (∀ i j, twirl C i j = ∑ k:F,(modeWeight C k:ℂ)*mode k i*cc (mode k j)) := by
  obtain ⟨ht,_,_,hs⟩ := physical_twirl C hh hp hd
  refine ⟨fun k => div_nonneg (hp (mode k)) (by norm_num),weights_sum C hd,?_⟩
  intro i j
  simpa only [twirl_preserves_physical_weights] using circ_modes (twirl C) ht hs i j

end RTPhysicalLatitude

#print axioms RTPhysicalLatitude.source_literal
#print axioms RTPhysicalLatitude.physical_twirl
#print axioms RTPhysicalLatitude.physical_matrix_supplies_latitude
#print axioms RTPhysicalLatitude.calibrated_twirl
#print axioms RTPhysicalLatitude.twirl_physical_fourier
