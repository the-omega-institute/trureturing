/- GID: D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle
   mirror-E: none(waiver:exact-symbolic-matrix-argument)
   anchors: []
   utility: none
   digest: Complementary involution-sector unitaries have opposite squared determinants, precluding a three-frame cycle. -/

import D5.S3.Quantum.Gauge.KobayashiMaskawaJarlskogRigidity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/- Reuse: protected KobayashiMaskawaJarlskogRigidity.jarlskog_universal_all_quartets
   and u3_jarlskog_zero_iff_real_rephasable supply respectively the
   nondegenerate propagation and the full real-rephasing dichotomy. The
   new proof concerns complementary entry probabilities, real ratio
   rigidity, the exceptional support zero and the determinant cocycle.
   No new CKM parametrization or generic quartet proof is introduced. -/

noncomputable section
open Matrix
open scoped Matrix BigOperators ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.FourierCircuit.InvolutionDeterminantCocycle

open D5.S3.Quantum.Gauge.KobayashiMaskawaJarlskogRigidity
  (biRephase IsUnitPhases quartet jarlskog eps3 jarlskog_universal_all_quartets
    u3_jarlskog_zero_iff_real_rephasable)

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ
private abbrev U (A : M) : Prop := A ∈ unitaryGroup (Fin 3) ℂ
private def cap (A : M) : Prop := ∀ i j, Complex.normSq (A i j) ≤ 2/3
private def pairData (A B : M) : Prop :=
  (∀ i j, Complex.normSq (A i j)+Complex.normSq (B i j)=2/3) ∧
  (∀ i j, (A i j*conj (B i j)).re=0)

private theorem row_orth (A : M) (hA : U A) (i j : Fin 3) :
    ∑ k, A i k * conj (A j k) = if i=j then 1 else 0 := by
  have h := congrArg (fun X : M => X i j) (Matrix.mem_unitaryGroup_iff.mp hA)
  simpa [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,Matrix.one_apply] using h

private theorem row_norm (A : M) (hA : U A) (i : Fin 3) :
    ∑ k, Complex.normSq (A i k)=1 := by
  have h := congrArg Complex.re (row_orth A hA i i)
  rw [Fin.sum_univ_three] at h ⊢
  simpa [Complex.add_re,Complex.mul_conj] using h

private theorem col_norm (A : M) (hA : U A) (j : Fin 3) :
    ∑ i, Complex.normSq (A i j)=1 := by
  have h := congrArg (fun X : M => X j j) (Matrix.mem_unitaryGroup_iff'.mp hA)
  have h' : ∑ i, A i j*conj (A i j)=1 := by
    simpa [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,Matrix.one_apply,mul_comm] using h
  have hr := congrArg Complex.re h'
  rw [Fin.sum_univ_three] at hr ⊢
  simpa [Complex.add_re,Complex.mul_conj] using hr

private theorem pair_caps (A B : M) (h : pairData A B) : cap A ∧ cap B := by
  refine ⟨?_,?_⟩ <;> intro i j
  · linarith [h.1 i j,Complex.normSq_nonneg (B i j)]
  · linarith [h.1 i j,Complex.normSq_nonneg (A i j)]

private theorem row_two_zero (A : M) (hA : U A) (hcap : cap A)
    (i j k : Fin 3) (hjk : j≠k) (hj : A i j=0) (hk : A i k=0) : False := by
  have h := row_norm A hA i
  have h0 := hcap i 0
  have h1 := hcap i 1
  have h2 := hcap i 2
  fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> linarith

private theorem col_two_zero (A : M) (hA : U A) (hcap : cap A)
    (i j k : Fin 3) (hik : i≠k) (hi : A i j=0) (hk : A k j=0) : False := by
  have h := col_norm A hA j
  have h0 := hcap 0 j
  have h1 := hcap 1 j
  have h2 := hcap 2 j
  fin_cases i <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> linarith

private theorem col_other_nonzero (A : M) (hA : U A) (hcap : cap A)
    (i j : Fin 3) : ∃ k : Fin 3, k≠i ∧ A k j≠0 := by
  classical
  by_contra h
  push_neg at h
  have hn := col_norm A hA j
  have hc := hcap i j
  have hs : (∑ k : Fin 3, Complex.normSq (A k j))=Complex.normSq (A i j) := by
    exact Finset.sum_eq_single i
      (fun k _ hk => by rw [h k hk,Complex.normSq_zero])
      (by simp)
  rw [hs] at hn
  linarith

private theorem row_has_nonzero (A : M) (hA : U A) (i : Fin 3) :
    ∃ k : Fin 3, A i k≠0 := by
  classical
  by_contra h
  push_neg at h
  have hn := row_norm A hA i
  simp [h] at hn

private theorem only_one_zero (A : M) (hA : U A) (hcap : cap A)
    (i j k l : Fin 3) (hij : A i j=0) (hkl : A k l=0) : i=k ∧ j=l := by
  classical
  by_cases hik : i=k
  · subst k
    refine ⟨rfl,?_⟩
    by_contra hjl
    exact row_two_zero A hA hcap i j l hjl hij hkl
  by_cases hjl : j=l
  · subst l
    exact (col_two_zero A hA hcap i j k hik hij hkl).elim
  have hm : ∃ m : Fin 3, m≠j ∧ m≠l := by
    have h : ∀ j l : Fin 3, j ≠ l → ∃ m : Fin 3, m ≠ j ∧ m ≠ l := by decide
    exact h j l hjl
  obtain ⟨m,hmj,hml⟩ := hm
  have hs : (∑ c : Fin 3,A i c*conj (A k c))=A i m*conj (A k m) := by
    apply Finset.sum_eq_single m
    · intro c _ hcm
      have hc : c=j ∨ c=l := by omega
      rcases hc with rfl|rfl
      · simp [hij]
      · simp [hkl]
    · simp
  have ho := row_orth A hA i k
  rw [if_neg hik,hs] at ho
  rcases mul_eq_zero.mp ho with h|h
  · exact (row_two_zero A hA hcap i j m (Ne.symm hmj) hij h).elim
  · have h' : A k m=0 := by simpa using h
    exact (row_two_zero A hA hcap k l m (Ne.symm hml) hkl h').elim

private theorem nonzero_quartet (A : M) (hA : U A) (hJ : jarlskog A≠0)
    (i j k l : Fin 3) (hik : i≠k) (hjl : j≠l) :
    (quartet A i j k l).im≠0 := by
  rw [jarlskog_universal_all_quartets hA]
  apply mul_ne_zero hJ
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    try contradiction
  all_goals norm_num [eps3,Fin.sum_univ_three,Fin.reduceAdd]

private theorem nonzero_entries (A : M) (hA : U A) (hJ : jarlskog A≠0) :
    ∀ i j, A i j≠0 := by
  intro i j h
  have hi : i≠i+1 := by fin_cases i <;> decide
  have hj : j≠j+1 := by fin_cases j <;> decide
  have hq := nonzero_quartet A hA hJ i j (i+1) (j+1) hi hj
  exact hq (by simp [quartet,h])

private theorem ratio_repr (a b : ℂ) (ha : a≠0) (hab : (a*conj b).re=0) :
    b = Complex.I * ((b/a).im : ℂ) * a := by
  have hba : (b/a).re=0 := by
    rw [Complex.div_re]
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hab
    have hn : b.re*a.re+b.im*a.im=0 := by linarith
    rw [← add_div,hn,zero_div]
  have he : b/a=Complex.I*((b/a).im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hba]
  calc
    b = (b/a)*a := (div_mul_cancel₀ _ ha).symm
    _ = _ := congrArg (fun z : ℂ => z*a) he

private theorem real_kernel (z : Fin 3→ℂ) (c : Fin 3→ℝ)
    (hz : z 0+z 1+z 2=0) (hc : ∑ k, (c k : ℂ)*z k=0)
    (hne : (z 0*conj (z 1)).im≠0) :
    ∀ k l : Fin 3, c k=c l := by
  have hz2 : z 2=-(z 0+z 1) := by linear_combination hz
  rw [Fin.sum_univ_three,hz2] at hc
  have h : ((c 0-c 2 : ℝ):ℂ)*z 0+((c 1-c 2 : ℝ):ℂ)*z 1=0 := by
    push_cast
    linear_combination hc
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.zero_re] at hr
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,Complex.zero_im] at hi
  have h0 : (c 0-c 2)*(z 0*conj (z 1)).im=0 := by
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination (z 1).re*hi-(z 1).im*hr
  have h1 : (c 1-c 2)*(z 0*conj (z 1)).im=0 := by
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination (z 0).im*hr-(z 0).re*hi
  have h02 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hne)
  have h12 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)
  intro k l
  fin_cases k <;> fin_cases l <;> simp [h02,h12]

private theorem nondegenerate_det (A B : M) (hA : U A) (hB : U B)
    (h : pairData A B) (hJ : jarlskog A≠0) : B.det^2+A.det^2=0 := by
  classical
  have hAn := nonzero_entries A hA hJ
  let R := fun i k => (B i k/A i k).im
  have hR (i k : Fin 3) : B i k=Complex.I*(R i k : ℂ)*A i k :=
    ratio_repr _ _ (hAn i k) (h.2 i k)
  have hprod (i j : Fin 3) (hij : i≠j) (k l : Fin 3) :
      R i k*R j k=R i l*R j l := by
    let z := fun k => A i k*conj (A j k)
    let c := fun k => R i k*R j k
    have hz := row_orth A hA i j
    rw [if_neg hij,Fin.sum_univ_three] at hz
    have hc := row_orth B hB i j
    rw [if_neg hij] at hc
    have heq (k : Fin 3) : B i k*conj (B j k)=(c k : ℂ)*z k := by
      rw [hR i k,hR j k]
      simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,c,z,Complex.ofReal_mul]
      calc
        _ = (-(Complex.I*Complex.I))*((R i k : ℂ)*(R j k : ℂ)*(A i k*conj (A j k))) := by ring
        _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul] <;> ring
    simp_rw [heq] at hc
    have hq := nonzero_quartet A hA hJ i 0 j 1 hij (by decide)
    have hzIm : (z 0*conj (z 1)).im≠0 := by
      convert hq using 2
      simp only [z,quartet,Complex.star_def,map_mul,starRingEnd_self_apply]
      ring
    exact real_kernel z c hz hc hzIm k l
  have hRn (i k : Fin 3) : R i k≠0 := by
    intro h0
    obtain ⟨l,hl⟩ := row_has_nonzero B hB i
    have hRl : R i l≠0 := by
      intro hz
      exact hl (by simp [hR i l,hz])
    have hrest (j : Fin 3) (hji : j≠i) : B j l=0 := by
      have hp := hprod i j (Ne.symm hji) k l
      rw [h0,zero_mul] at hp
      have hzero : R j l=0 := (mul_eq_zero.mp hp.symm).resolve_left hRl
      simp [hR j l,hzero]
    have ⟨_,hcapB⟩ := pair_caps A B h
    obtain ⟨j,hji,hjl⟩ := col_other_nonzero B hB hcapB i l
    exact hjl (hrest j hji)
  let e := fun k => R 0 k/R 0 0
  have he (k : Fin 3) (i : Fin 3) : R i k=R i 0*e k := by
    let x := fun i => R i k/R i 0
    have hx (i : Fin 3) : x i≠0 := div_ne_zero (hRn i k) (hRn i 0)
    have hxx (i j : Fin 3) (hij : i≠j) : x i*x j=1 := by
      dsimp [x]
      field_simp [hRn i 0,hRn j 0] <;>
        linear_combination hprod i j hij k 0
    have h01 := hxx 0 1 (by decide)
    have h02 := hxx 0 2 (by decide)
    have h12 := hxx 1 2 (by decide)
    have h12eq : x 1=x 2 := mul_left_cancel₀ (hx 0) (h01.trans h02.symm)
    have h01eq : x 0=x 1 := by
      rw [← h12eq] at h12
      exact mul_right_cancel₀ (hx 1) (h01.trans h12.symm)
    have hall : x i=x 0 := by fin_cases i <;> simp [h01eq,h12eq]
    dsimp [x] at hall
    dsimp [e]
    field_simp [hRn i 0,hRn 0 0] at hall ⊢
    nlinarith [hall]
  have he2 (k : Fin 3) : e k^2=1 := by
    have hp := hprod 0 1 (by decide) k 0
    rw [he k 0,he k 1] at hp
    have hzero : (R 0 0*R 1 0)*(e k^2-1)=0 := by linear_combination hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (hRn 0 0) (hRn 1 0)))
  have hrow2 (i : Fin 3) : R i 0^2=1 := by
    have hnB := row_norm B hB i
    have hnA := row_norm A hA i
    have hnorm (k : Fin 3) : Complex.normSq (B i k)=
        R i 0^2*Complex.normSq (A i k) := by
      rw [hR i k,he k i,Complex.normSq_mul,Complex.normSq_mul,
        Complex.normSq_I,one_mul,Complex.normSq_ofReal]
      calc
        _ = (R i 0 * e k)^2 * Complex.normSq (A i k) := by ring
        _ = _ := by rw [mul_pow,he2,mul_one]
    simp_rw [hnorm] at hnB
    rw [← Finset.mul_sum,hnA,mul_one] at hnB
    exact hnB
  have hmat : B=Complex.I •
      (Matrix.diagonal (fun i => (R i 0 : ℂ))*A*
        Matrix.diagonal (fun k => (e k : ℂ))) := by
    ext i j
    rw [hR i j,he j i]
    simp [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    push_cast
    ring
  have hD₁ : (Matrix.diagonal (fun i => (R i 0 : ℂ))).det^2=1 := by
    rw [Matrix.det_diagonal,← Finset.prod_pow]
    simp_rw [← Complex.ofReal_pow,hrow2]
    simp
  have hD₂ : (Matrix.diagonal (fun k => (e k : ℂ))).det^2=1 := by
    rw [Matrix.det_diagonal,← Finset.prod_pow]
    simp_rw [← Complex.ofReal_pow,he2]
    simp
  rw [hmat,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul]
  simp only [Fintype.card_fin,mul_pow,hD₁,hD₂,one_mul,mul_one]
  rw [← pow_mul,show 3*2=2*3 by norm_num,pow_mul,Complex.I_sq]
  ring

private theorem phase_norm (α : Fin 3→ℂ) (h : IsUnitPhases α) (i : Fin 3) :
    Complex.normSq (α i)=1 := by rw [Complex.normSq_eq_norm_sq,h i,one_pow]

private theorem phase_unit (α : Fin 3→ℂ) (h : IsUnitPhases α) (i : Fin 3) :
    α i*conj (α i)=1 := by rw [Complex.mul_conj,phase_norm α h i]; norm_num

private theorem diag_unit (α : Fin 3→ℂ) (h : IsUnitPhases α) :
    U (Matrix.diagonal α) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [Matrix.diagonal_apply,Matrix.one_apply,Complex.star_def,phase_unit α h]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]

private theorem rephase_eq (A : M) (α β : Fin 3→ℂ) :
    biRephase α β A = Matrix.diagonal α * A * Matrix.diagonal (fun j=>conj (β j)) := by
  ext i j
  simp [biRephase,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.star_def]

private theorem rephase_unit (A : M) (hA : U A) (α β : Fin 3→ℂ)
    (hα : IsUnitPhases α) (hβ : IsUnitPhases β) : U (biRephase α β A) := by
  rw [rephase_eq]
  have hc : IsUnitPhases (fun i=>conj (β i)) := by intro i; simpa using hβ i
  exact mul_mem (mul_mem (diag_unit α hα) hA) (diag_unit _ hc)

private theorem rephase_pair (A B : M) (h : pairData A B)
    (α β : Fin 3→ℂ) (hα : IsUnitPhases α) (hβ : IsUnitPhases β) :
    pairData (biRephase α β A) (biRephase α β B) := by
  constructor
  · intro i j
    simpa [biRephase,Complex.star_def,Complex.normSq_mul,Complex.normSq_conj,
      phase_norm α hα,phase_norm β hβ] using h.1 i j
  · intro i j
    have hh : biRephase α β A i j*conj (biRephase α β B i j)=
        A i j*conj (B i j) := by
      simp only [biRephase,Matrix.of_apply,Complex.star_def,map_mul,
        starRingEnd_self_apply]
      calc
        _ = (α i*conj (α i))*(β j*conj (β j))*(A i j*conj (B i j)) := by ring
        _ = _ := by rw [phase_unit α hα,phase_unit β hβ,one_mul,one_mul]
    rw [hh]
    exact h.2 i j

private theorem det_unit (A : M) (hA : U A) : A.det*conj A.det=1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp hA)
  rw [Matrix.star_eq_conjTranspose,Matrix.det_mul,Matrix.det_conjTranspose,
    Matrix.det_one,Complex.star_def] at h
  exact h

private theorem det_real_sq (A : M) (hA : U A) (hr : ∀ i j, (A i j).im=0) :
    A.det^2=1 := by
  have hh : Aᴴ=Aᵀ := by
    ext i j
    apply Complex.ext <;> simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,
      Complex.star_def,Complex.conj_re,Complex.conj_im,hr]
  have hd := congrArg Matrix.det hh
  rw [Matrix.det_conjTranspose,Matrix.det_transpose,Complex.star_def] at hd
  simpa [hd,pow_two] using det_unit A hA

private theorem det_imag_sq (A : M) (hA : U A) (hr : ∀ i j, (A i j).re=0) :
    A.det^2= -1 := by
  have hh : Aᴴ= -Aᵀ := by
    ext i j
    apply Complex.ext <;> simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,
      Complex.star_def,Complex.conj_re,Complex.conj_im,hr,Matrix.neg_apply]
  have hd := congrArg Matrix.det hh
  rw [Matrix.det_conjTranspose,Matrix.det_neg,Matrix.det_transpose,Complex.star_def] at hd
  norm_num at hd
  have h := det_unit A hA
  rw [hd] at h
  linear_combination -h

private theorem zero_fill (A B : M) (hA : U A) (hB : U B) (h : pairData A B)
    (hreal : ∀ i j, (A i j).im=0) : ∀ i j, (B i j).re=0 := by
  classical
  obtain ⟨hcA,hcB⟩ := pair_caps A B h
  have basic (i j : Fin 3) (hne : A i j≠0) : (B i j).re=0 := by
    have hAr : (A i j).re≠0 := by
      intro hz
      apply hne
      apply Complex.ext <;> simp [hz,hreal]
    have he := h.2 i j
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,hreal] at he
    exact he.resolve_left hAr
  intro i j
  by_cases hz : A i j=0
  · obtain ⟨k,hki,hBkj⟩ := col_other_nonzero B hB hcB i j
    have hAkj : A k j≠0 := fun h0 => hki (only_one_zero A hA hcA k j i j h0 hz).1
    have hBkr : (B k j).re=0 := basic k j hAkj
    have hBki : (B k j).im≠0 := by
      intro h0
      apply hBkj
      apply Complex.ext <;> simp [h0,hBkr]
    have hrow := congrArg Complex.im (row_orth B hB i k)
    rw [if_neg (Ne.symm hki),Fin.sum_univ_three,Complex.add_im,Complex.add_im,
      Complex.zero_im] at hrow
    have hsum : (∑ l : Fin 3, (B i l*conj (B k l)).im)=0 := by
      simpa [Fin.sum_univ_three] using hrow
    have hsingle : (∑ l : Fin 3, (B i l*conj (B k l)).im) =
        (B i j*conj (B k j)).im := by
      apply Finset.sum_eq_single j
      · intro l _ hlj
        have hAil : A i l≠0 := fun h0 => hlj (only_one_zero A hA hcA i l i j h0 hz).2
        have hAkl : A k l≠0 := fun h0 => hki (only_one_zero A hA hcA k l i j h0 hz).1
        simp [Complex.mul_im,Complex.conj_re,Complex.conj_im,basic _ _ hAil,basic _ _ hAkl]
      · simp
    rw [hsingle,Complex.mul_im,Complex.conj_re,Complex.conj_im,hBkr,mul_zero,add_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (neg_ne_zero.mpr hBki)
  · exact basic i j hz

private theorem degenerate_det (A B : M) (hA : U A) (hB : U B)
    (h : pairData A B) (hJ : jarlskog A=0) : B.det^2+A.det^2=0 := by
  obtain ⟨α,β,hα,hβ,hreal⟩ := (u3_jarlskog_zero_iff_real_rephasable hA).mp hJ
  let Ap := biRephase α β A
  let Bp := biRephase α β B
  have hAp : U Ap := rephase_unit A hA α β hα hβ
  have hBp : U Bp := rephase_unit B hB α β hα hβ
  have hp : pairData Ap Bp := rephase_pair A B h α β hα hβ
  have hAp2 := det_real_sq Ap hAp hreal
  have hBp2 := det_imag_sq Bp hBp (zero_fill Ap Bp hAp hBp hp hreal)
  let C := (Matrix.diagonal α).det*(Matrix.diagonal (fun j=>conj (β j))).det
  have hC : C≠0 := by
    dsimp [C]
    rw [Matrix.det_diagonal,Matrix.det_diagonal]
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intro i _
    · have h := phase_unit α hα i
      exact fun hz => by rw [hz,zero_mul] at h; norm_num at h
    · have h := phase_unit β hβ i
      exact fun hz => by rw [hz,mul_zero] at h; norm_num at h
  have hApd : Ap.det=C*A.det := by
    dsimp [Ap,C]
    rw [rephase_eq,Matrix.det_mul,Matrix.det_mul]; ring
  have hBpd : Bp.det=C*B.det := by
    dsimp [Bp,C]
    rw [rephase_eq,Matrix.det_mul,Matrix.det_mul]; ring
  have hz : C^2*(B.det^2+A.det^2)=0 := by
    rw [hApd] at hAp2
    rw [hBpd] at hBp2
    linear_combination hAp2+hBp2
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hC)

/-- For literal complementary three-channel involution transfers, the
    squared determinants are opposite. The zero-entry and Jarlskog-degenerate
    cases are included. -/
theorem pair_determinant_opposite (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A ∈ unitaryGroup (Fin 3) ℂ) (hB : B ∈ unitaryGroup (Fin 3) ℂ)
    (hn : ∀ i j, Complex.normSq (A i j)+Complex.normSq (B i j)=2/3)
    (hr : ∀ i j, (A i j*conj (B i j)).re=0) :
    B.det^2+A.det^2=0 := by
  by_cases hJ : jarlskog A=0
  · exact degenerate_det A B hA hB ⟨hn,hr⟩ hJ
  · exact nondegenerate_det A B hA hB ⟨hn,hr⟩ hJ

private theorem relative_unit (A B : M) (hA : U A) (hB : U B) :
    U (Aᴴ * B) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hb := Matrix.mem_unitaryGroup_iff.mp hB
  have ha := Matrix.mem_unitaryGroup_iff'.mp hA
  rw [Matrix.star_eq_conjTranspose] at ha hb
  rw [show Aᴴ * B * (Bᴴ * A) = Aᴴ * (B * Bᴴ) * A by noncomm_ring,hb,mul_one,ha]

private theorem det_cycle (A : Fin 3→M) (hA : ∀ i,U (A i)) :
    ((A 0)ᴴ*A 1).det * ((A 1)ᴴ*A 2).det * ((A 2)ᴴ*A 0).det=1 := by
  simp only [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def]
  calc
    _ = ((A 0).det*conj (A 0).det)*
      ((A 1).det*conj (A 1).det)*((A 2).det*conj (A 2).det) := by ring
    _ = 1 := by rw [det_unit _ (hA 0),det_unit _ (hA 1),det_unit _ (hA 2),one_mul,one_mul]

/-- Three actual full packet sector-frame pairs cannot all be mutually
    unbiased under the same balanced involution. The hypotheses are the
    literal two-point Fourier overlap conditions on all three relative pairs. -/
theorem no_three_full_involution_frames
    (A B : Fin 3→Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i,A i ∈ unitaryGroup (Fin 3) ℂ)
    (hB : ∀ i,B i ∈ unitaryGroup (Fin 3) ℂ)
    (hn : ∀ i j : Fin 3, i≠j → ∀ r s,
      Complex.normSq (((A i)ᴴ*A j) r s)+Complex.normSq (((B i)ᴴ*B j) r s)=2/3)
    (hr : ∀ i j : Fin 3, i≠j → ∀ r s,
      ((((A i)ᴴ*A j) r s)*conj (((B i)ᴴ*B j) r s)).re=0) : False := by
  have hp (i j : Fin 3) (hij : i≠j) :
      (((B i)ᴴ*B j).det)^2+(((A i)ᴴ*A j).det)^2=0 :=
    pair_determinant_opposite _ _ (relative_unit _ _ (hA i) (hA j))
      (relative_unit _ _ (hB i) (hB j)) (hn i j hij) (hr i j hij)
  have h01 := hp 0 1 (by decide)
  have h12 := hp 1 2 (by decide)
  have h20 := hp 2 0 (by decide)
  have hca := congrArg (fun z : ℂ => z^2) (det_cycle A hA)
  have hcb := congrArg (fun z : ℂ => z^2) (det_cycle B hB)
  simp only [mul_pow,one_pow] at hca hcb
  have h1 : (((B 0)ᴴ*B 1).det)^2= -(((A 0)ᴴ*A 1).det)^2 := by linear_combination h01
  have h2 : (((B 1)ᴴ*B 2).det)^2= -(((A 1)ᴴ*A 2).det)^2 := by linear_combination h12
  have h3 : (((B 2)ᴴ*B 0).det)^2= -(((A 2)ᴴ*A 0).det)^2 := by linear_combination h20
  rw [h1,h2,h3] at hcb
  have hbad : (1 : ℂ) = -1 := by linear_combination -hcb-hca
  norm_num at hbad

#print axioms pair_determinant_opposite
#print axioms no_three_full_involution_frames
end D5.S3.Quantum.FourierCircuit.InvolutionDeterminantCocycle
