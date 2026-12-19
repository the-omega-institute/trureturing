/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin
   mirror-E: none(waiver:literal-rank-two-source-quotient-sdp)
   anchors: []
   utility: none
   digest: Exact four-mode duals separate the loose phase relaxation from the positive companion-quotient optimum and give a robust noncirculant source margin. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeSupplier
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def cyc (h x : Quad) : Quad :=
  ⟨h.a*x.a+h.b*x.d+h.c*x.c+h.d*x.b,
   h.a*x.b+h.b*x.a+h.c*x.d+h.d*x.c,
   h.a*x.c+h.b*x.b+h.c*x.a+h.d*x.d,
   h.a*x.d+h.b*x.c+h.c*x.b+h.d*x.a⟩

noncomputable def h : Quad := ⟨3/4,1/4,0,0⟩
noncomputable def k : Quad := ⟨9/16,3/8,1/16,0⟩
noncomputable def looseWitness : Quad := ⟨13/18,0,1/6,1/9⟩
noncomputable def quotientWitness : Quad := ⟨19/26,0,11/78,5/39⟩

def simplex (x : Quad) : Prop :=
  0≤x.a ∧ 0≤x.b ∧ 0≤x.c ∧ 0≤x.d ∧ x.a+x.b+x.c+x.d=1

def phaseFeasible (v : Quad) (t : ℝ) : Prop :=
  5/4-2*v.a≤t ∧ 1/8≤v.b ∧ 1/8≤v.c ∧ 1/8≤v.d

private theorem square_source : cyc h h=k := by
  norm_num [cyc,h,k]

theorem loose_dual (x : Quad) (hx : x.a+x.b+x.c+x.d=1) :
    (cyc h x).a+(7/9)*(cyc h x).c+(2/3)*(cyc h x).d+(5/9)*x.b=3/4 := by
  unfold cyc h
  dsimp
  linear_combination (3/4:ℝ)*hx

theorem quotient_dual (x : Quad) (hx : x.a+x.b+x.c+x.d=1) :
    (cyc k x).a+(9/13)*(cyc k x).c+(16/39)*(cyc k x).d+(25/78)*x.b=63/104 := by
  unfold cyc k
  dsimp
  linear_combination (63/104:ℝ)*hx

theorem loose_optimum (x : Quad) (t : ℝ) (hx : simplex x) (ht : phaseFeasible (cyc h x) t) :
    1/9≤t := by
  have hd := loose_dual x hx.2.2.2.2
  linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]

theorem quotient_optimum (x : Quad) (t : ℝ) (hx : simplex x) (ht : phaseFeasible (cyc k x) t) :
    49/156≤t := by
  have hd := quotient_dual x hx.2.2.2.2
  linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]

theorem loose_attains : simplex looseWitness ∧ phaseFeasible (cyc h looseWitness) (1/9) := by
  norm_num [phaseFeasible,simplex,cyc,h,looseWitness]

theorem quotient_attains : simplex quotientWitness ∧ phaseFeasible (cyc k quotientWitness) (49/156) := by
  norm_num [phaseFeasible,simplex,cyc,k,quotientWitness]

private theorem quad_ext {u v : Quad}
    (ha : u.a=v.a) (hb : u.b=v.b) (hc : u.c=v.c) (hd : u.d=v.d) : u=v := by
  cases u
  cases v
  simp_all

theorem loose_unique (x : Quad) (hx : simplex x) (ht : phaseFeasible (cyc h x) (1/9)) :
    x=looseWitness := by
  have hd := loose_dual x hx.2.2.2.2
  have lb : x.b=0 := by linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]
  have lc : (cyc h x).c=1/8 := by linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]
  have ld : (cyc h x).d=1/8 := by linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]
  have hs := hx.2.2.2.2
  unfold cyc h at lc ld
  dsimp at lc ld
  apply quad_ext <;> dsimp [looseWitness] <;> linarith only [lb,lc,ld,hs]

theorem quotient_unique (x : Quad) (hx : simplex x) (ht : phaseFeasible (cyc k x) (49/156)) :
    x=quotientWitness := by
  have hd := quotient_dual x hx.2.2.2.2
  have lb : x.b=0 := by linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]
  have lc : (cyc k x).c=1/8 := by linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]
  have ld : (cyc k x).d=1/8 := by linarith only [hd,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2]
  have hs := hx.2.2.2.2
  unfold cyc k at lc ld
  dsimp at lc ld
  apply quad_ext <;> dsimp [quotientWitness] <;> linarith only [lb,lc,ld,hs]

def fourier (x : Quad) (z : ℂ) : ℂ := x.a+x.b*z+x.c*z^2+x.d*z^3

theorem fourier_product (h x : Quad) (z : ℂ) (hz : z^4=1) :
    fourier (cyc h x) z=fourier h z*fourier x z := by
  unfold fourier cyc
  push_cast
  linear_combination -((h.b:ℂ)*x.d+(h.c:ℂ)*x.c+(h.d:ℂ)*x.b+
    ((h.c:ℂ)*x.d+(h.d:ℂ)*x.c)*z+(h.d:ℂ)*x.d*z^2)*hz

noncomputable def sourceSpinor (z : ℂ) : ℂ × ℂ :=
  ((Real.sqrt (3/4) : ℝ), (Real.sqrt (1/4):ℝ)*z)

local notation "Cconj" => starRingEnd ℂ

/-- The source coefficients are the literal Gram of two-component
spinors, and no ancillary scaling is hidden in the Fourier weights. -/
theorem actual_source_gram (u v : ℂ) :
    (sourceSpinor u).1*Cconj (sourceSpinor v).1+(sourceSpinor u).2*Cconj (sourceSpinor v).2 =
      fourier h (u*Cconj v) := by
  have ea : (Real.sqrt (3/4:ℝ):ℂ)^2 = (3/4:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (show (0:ℝ)≤3/4 by norm_num)]
    norm_num
  have eb : (Real.sqrt (1/4:ℝ):ℂ)^2 = (1/4:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (show (0:ℝ)≤1/4 by norm_num)]
    norm_num
  unfold sourceSpinor fourier h
  simp only [Complex.conj_ofReal,map_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
  linear_combination ea+(u*Cconj v)*eb

theorem distinct_source_wedge (u v : ℂ) (hh : u≠v) :
    (sourceSpinor u).1*(sourceSpinor v).2-(sourceSpinor u).2*(sourceSpinor v).1 ≠ 0 := by
  have ea : (Real.sqrt (3/4:ℝ):ℂ)≠0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (show (0:ℝ)<3/4 by norm_num))
  have eb : (Real.sqrt (1/4:ℝ):ℂ)≠0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (show (0:ℝ)<1/4 by norm_num))
  have he : (sourceSpinor u).1*(sourceSpinor v).2-(sourceSpinor u).2*(sourceSpinor v).1 =
      (Real.sqrt (3/4:ℝ):ℂ)*(Real.sqrt (1/4:ℝ):ℂ)*(v-u) := by
    unfold sourceSpinor
    dsimp
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero ea eb) (sub_ne_zero.mpr (Ne.symm hh))

private theorem roots_sum (z : ℂ) (hz : z^4=1) (hn : z≠1) :
    1+z+z^2+z^3=0 := by
  have hh : (z-1)*(1+z+z^2+z^3)=0 := by linear_combination hz
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hn)

theorem loose_literal_coherent (z : ℂ) (hz : z^4=1) (hn : z≠1) :
    2*fourier h z*fourier looseWitness z=(1-(1/9:ℂ))+(1/9:ℂ)*z := by
  rw [mul_assoc,←fourier_product h looseWitness z hz]
  unfold fourier cyc h looseWitness
  push_cast
  linear_combination (1/4:ℂ)*roots_sum z hz hn

theorem quotient_literal_coherent (z : ℂ) (hz : z^4=1) (hn : z≠1) :
    2*fourier h z*fourier h z*fourier quotientWitness z=
      (1-(49/156:ℂ))+(49/156:ℂ)*z := by
  rw [mul_assoc (2:ℂ),←fourier_product h h z hz,square_source]
  rw [mul_assoc,←fourier_product k quotientWitness z hz]
  unfold fourier cyc k quotientWitness
  push_cast
  linear_combination (1/4:ℂ)*roots_sum z hz hn

theorem antipodal_loose_invalid :
    fourier h (-1)=1/2 ∧ fourier looseWitness (-1)=7/9 ∧
      ¬ ∃ c : ℂ, ‖c‖≤1 ∧ fourier h (-1)*c=fourier looseWitness (-1) := by
  have h0 : fourier h (-1)=1/2 := by norm_num [fourier,h]
  have h1 : fourier looseWitness (-1)=7/9 := by norm_num [fourier,looseWitness]
  refine ⟨h0,h1,?_⟩
  rintro ⟨c,hc,he⟩
  rw [h0,h1] at he
  have ce : c=(14/9:ℂ) := by linear_combination 2*he
  rw [ce] at hc
  have hn : ‖(14/9:ℂ)‖=(14/9:ℝ) := by
    have he : (14/9:ℂ)=((14/9:ℝ):ℂ) := by norm_num
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  rw [hn] at hc
  linarith

open scoped BigOperators

/-- Full-coordinate supplier of the readout error: unit-phase coordinates
weigh all sixteen entries by 1/16 and diagonal perturbations vanish. -/
theorem entrywise_fourier_error (M N C : Fin 4 → Fin 4 → ℂ) (z : Fin 4 → ℂ)
    (eta : ℝ)
    (hz : ∀ i, ‖z i‖=1)
    (hC : ∀ i j, ‖C i j‖≤1)
    (hdiag : ∀ i, M i i=N i i)
    (hoff : ∀ i j, i≠j → ‖M i j-N i j‖≤eta) :
    (∑ i : Fin 4, ∑ j : Fin 4, (Cconj (z i)*(M i j-N i j)*C i j*z j).re)/16
      ≤ 3*eta/4 := by
  classical
  have hpoint (i j : Fin 4) : (Cconj (z i)*(M i j-N i j)*C i j*z j).re ≤
      (if i=j then 0 else eta) := by
    by_cases h : i=j
    · subst j
      simp [hdiag]
    · rw [ite_eq_right h]
      have ho : ‖Cconj (z i)*(M i j-N i j)*C i j*z j‖≤eta := by
        simp only [Complex.norm_mul,Complex.norm_conj,hz,one_mul,mul_one]
        calc
          ‖M i j-N i j‖*‖C i j‖ ≤ ‖M i j-N i j‖*1 :=
            mul_le_mul_of_nonneg_left (hC i j) (norm_nonneg _)
          _ ≤ eta := by simpa using hoff i j h
      exact le_trans (Complex.re_le_norm _) ho
  have hs (i : Fin 4) : (∑ j : Fin 4, (if i=j then 0 else eta))=3*eta := by
    have he (j : Fin 4) : (if i=j then 0 else eta)=eta-(if i=j then eta else 0) := by
      split <;> simp_all
    simp_rw [he]
    simp [Finset.sum_sub_distrib]
    ring
  have ht (i : Fin 4) : (∑ j : Fin 4, (Cconj (z i)*(M i j-N i j)*C i j*z j).re) ≤ 3*eta := by
    rw [←hs i]
    exact Finset.sum_le_sum (fun j _ => hpoint i j)
  have hi := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => ht i)
  have he : (∑ _i : Fin 4, 3*eta)=12*eta := by
    simp
    ring
  rw [he] at hi
  linarith only [hi]

/-- At arbitrary target-gauge readouts keep just the exact error bound on
each mode. The written supplier is the entrywise squared-Hadamard estimate. -/
private theorem perturbed_quotient_margin (x v : Quad) (eta t : ℝ) (hx : simplex x)
    (ht : phaseFeasible v t)
    (ha : v.a-(cyc k x).a≤3*eta/4)
    (hc : v.c-(cyc k x).c≤3*eta/4)
    (hd : v.d-(cyc k x).d≤3*eta/4) :
    49/156-(41/13)*eta≤t := by
  have he := quotient_dual x hx.2.2.2.2
  linarith only [he,hx.2.1,ht.1,ht.2.2.1,ht.2.2.2,ha,hc,hd]


/-- The two scalar feasibility problems have attained optima. Squaring
the source convolves its coefficients before testing the companion. -/
theorem scalar_relaxation_optima :
    IsLeast {t : ℝ | ∃ x : Quad, simplex x ∧ phaseFeasible (cyc h x) t} (1/9) ∧
      IsLeast {t : ℝ | ∃ x : Quad, simplex x ∧ phaseFeasible (cyc (cyc h h) x) t} (49/156) := by
  rw [square_source]
  refine ⟨⟨⟨looseWitness,loose_attains⟩,?_⟩, ⟨⟨quotientWitness,quotient_attains⟩,?_⟩⟩
  · rintro t ⟨x,hx,ht⟩
    exact loose_optimum x t hx ht
  · rintro t ⟨x,hx,ht⟩
    exact quotient_optimum x t hx ht

open RTPhysicalLatitude

def perturbedCalibrated (M C : Mat) (t : ℝ) : Mat :=
  fun i j => 2 * (M i j * C i j) - (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)

private theorem mode_norm_eq_one (j i : F) : ‖mode j i‖ = 1 := by
  unfold mode
  generalize j*i = l
  have hone : ‖(1:ℂ)‖ = 1 := by
    rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
  fin_cases l <;> norm_num [root, Complex.norm_I, hone]

noncomputable def wave (j : F) : Mat :=
  fun i l => mode j i * Cconj (mode j l)

private noncomputable def quotientCompanion : Mat :=
  fun i l => (19/26:ℂ)*wave 0 i l + (11/78:ℂ)*wave 2 i l + (5/39:ℂ)*wave 3 i l

private theorem wave_test (j : F) (z : F → ℂ) :
    gramTest (wave j) z =
      let u := ∑ i : F, Cconj (z i) * mode j i
      u * Cconj u := by
  simp only [gramTest, wave, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem wave_test_nonneg (j : F) (z : F → ℂ) : 0 ≤ (gramTest (wave j) z).re := by
  rw [wave_test]
  dsimp only
  rw [Complex.mul_conj]
  exact Complex.normSq_nonneg _

private theorem quotientCompanion_positive : Positive quotientCompanion := by
  intro z
  have ht : gramTest quotientCompanion z =
      (19/26:ℂ)*gramTest (wave 0) z + (11/78:ℂ)*gramTest (wave 2) z +
        (5/39:ℂ)*gramTest (wave 3) z := by
    simp only [gramTest, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    unfold quotientCompanion
    ring
  rw [ht]
  have re_mul (c : ℝ) (u : ℂ) : (((c:ℝ):ℂ)*u).re = c*u.re := by simp [Complex.mul_re]
  have h0 : (19/26:ℂ) = ((19/26:ℝ):ℂ) := by norm_num
  have h2 : (11/78:ℂ) = ((11/78:ℝ):ℂ) := by norm_num
  have h3 : (5/39:ℂ) = ((5/39:ℝ):ℂ) := by norm_num
  rw [h0,h2,h3]
  simp only [Complex.add_re, re_mul]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (wave_test_nonneg 0 z))
    (mul_nonneg (by norm_num) (wave_test_nonneg 2 z)))
    (mul_nonneg (by norm_num) (wave_test_nonneg 3 z))

/-- The exact positive-companion optimum has a literal matrix witness.
The source is the fixed quarter-latitude Gram, and the companion uses
three nonnegative Fourier modes. -/
theorem quotient_matrix_attainment :
    ∃ C : Mat, Positive C ∧ (∀ i, C i i = 1) ∧
      Positive (calibrated (1/4) (49/156) C) ∧
      calibrated (1/4) (49/156) C = (fun i l => (49/156:ℂ)*wave 1 i l) := by
  have hcal : calibrated (1/4) (49/156) quotientCompanion =
      (fun i l => (49/156:ℂ)*wave 1 i l) := by
    funext i l
    fin_cases i <;> fin_cases l <;>
      norm_num [calibrated, sourceSquaredCompanion, sourceGram, quotientCompanion,
        wave, mode, root, Complex.conj_I, Complex.ofReal_sub, Complex.I_mul_I] <;>
      ring_nf <;> norm_num [Complex.I_sq] <;> ring
  refine ⟨quotientCompanion, quotientCompanion_positive, ?_, ?_, hcal⟩
  · intro i
    fin_cases i <;> norm_num [quotientCompanion, wave, mode, root,
      Complex.conj_I, Complex.I_mul_I]
  · rw [hcal]
    intro z
    have he : gramTest (fun i l => (49/156:ℂ)*wave 1 i l) z =
        (49/156:ℂ)*gramTest (wave 1) z := by
      simp only [gramTest, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [he, show (49/156:ℂ) = ((49/156:ℝ):ℂ) by norm_num]
    simpa [Complex.mul_re] using mul_nonneg (by norm_num : (0:ℝ) ≤ 49/156)
      (wave_test_nonneg 1 z)

/-- The baseline and the perturbed squared source are tested against the
same actual companion Gram. Their difference is controlled entry by entry. -/
theorem matrix_perturbed_quotient_margin (M C : Mat) (η t : ℝ)
    (hC : Positive C) (hdiag : ∀ i, C i i = 1)
    (hnorm : ∀ i j, ‖C i j‖ ≤ 1)
    (hMdiag : ∀ i, M i i = sourceGram (1/4) i i ^ 2)
    (hMoff : ∀ i j, i ≠ j → ‖M i j - sourceGram (1/4) i j ^ 2‖ ≤ η)
    (hpos : Positive (perturbedCalibrated M C t)) :
    49/156 - (41/13)*η ≤ t := by
  let x := modeWeight C
  let X : Quad := ⟨x 0, x 1, x 2, x 3⟩
  have hx (j : F) : 0 ≤ x j := div_nonneg (hC (mode j)) (by norm_num)
  have hs := weights_sum C hdiag
  change (∑ j : F, x j) = 1 at hs
  rw [Fin.sum_univ_four] at hs
  have hX : simplex X := ⟨hx 0,hx 1,hx 2,hx 3,hs⟩
  let Δ (j : F) : ℝ :=
    (∑ i : F, ∑ l : F, (Cconj (mode j i) *
      (M i l - sourceGram (1/4) i l ^ 2) * C i l * mode j l).re) / 16
  have hΔ (j : F) : Δ j ≤ 3*η/4 :=
    entrywise_fourier_error M (fun i l => sourceGram (1/4) i l ^ 2) C
      (mode j) η (mode_norm_eq_one j) hnorm hMdiag hMoff
  have hdiff (j : F) :
      gramTest (perturbedCalibrated M C t) (mode j) -
        gramTest (calibrated (1/4) t C) (mode j) =
      2 * ∑ i : F, ∑ l : F, Cconj (mode j i) *
        (M i l - sourceGram (1/4) i l ^ 2) * C i l * mode j l := by
    simp only [gramTest, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro l hl
    unfold perturbedCalibrated calibrated sourceSquaredCompanion
    ring
  have sum_re (f : F → ℂ) : (∑ i : F, f i).re = ∑ i : F, (f i).re := by
    exact map_sum Complex.reAddGroupHom f (Finset.univ : Finset F)
  have re_two (z : ℂ) : (2*z).re = 2*z.re := by norm_num [Complex.mul_re]
  have htests (j : F) :
      0 ≤ 32*(physicalMode (1/4) x j + Δ j) - 4 -
        (if j=0 then 16*(1-t) else 0) := by
    have hreal := congrArg Complex.re (hdiff j)
    simp only [Complex.sub_re, re_two, sum_re] at hreal
    have hscaled : 16*Δ j = ∑ i : F, ∑ l : F, (Cconj (mode j i) *
        (M i l - sourceGram (1/4) i l ^ 2) * C i l * mode j l).re := by
      dsimp [Δ]
      ring
    rw [← hscaled] at hreal
    rw [phase_re] at hreal
    have htest := hpos (mode j)
    linarith only [hreal,htest]
  let V : Quad := ⟨(cyc k X).a + Δ 0, (cyc k X).b + Δ 1,
    (cyc k X).c + Δ 2, (cyc k X).d + Δ 3⟩
  have hV : phaseFeasible V t := by
    have h0 := htests 0
    have h1 := htests 1
    have h2 := htests 2
    have h3 := htests 3
    norm_num [physicalMode,
      show (0:F)-1=3 by decide, show (0:F)-2=2 by decide,
      show (1:F)-1=0 by decide, show (1:F)-2=3 by decide,
      show (2:F)-1=1 by decide, show (2:F)-2=0 by decide,
      show (3:F)-1=2 by decide, show (3:F)-2=1 by decide] at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals dsimp [V, cyc, k, X]
    · linarith only [h0]
    · linarith only [h1]
    · linarith only [h2]
    · linarith only [h3]
  apply perturbed_quotient_margin X V η t hX hV
  · dsimp [V]
    linarith only [hΔ 0]
  · dsimp [V]
    linarith only [hΔ 2]
  · dsimp [V]
    linarith only [hΔ 3]


end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.loose_optimum
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.quotient_optimum
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.loose_attains
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.quotient_attains
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.loose_unique
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.quotient_unique
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.fourier_product
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.loose_literal_coherent
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.quotient_literal_coherent
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.antipodal_loose_invalid
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.matrix_perturbed_quotient_margin

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.actual_source_gram
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.distinct_source_wedge

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.entrywise_fourier_error
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalQuotientFourierMargin.quotient_matrix_attainment
