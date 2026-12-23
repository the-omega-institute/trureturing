/- GID: D5/S3/Quantum/Measurement/Dephasing/PairedRecordDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/PairedRecordDimension
   mirror-E: none(waiver:continuous-complex-visibility-data)
   anchors: []
   utility: none
   digest: Exact dimension classification of four complex environment records from six magnitudes. -/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

noncomputable section
namespace D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension

private def modulus (s t : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 1 else if i.val / 2 = j.val / 2 then s else t

/-- The four columns are pure environmental records; the diagonal fixes their norms. -/
def Realizable (d : ℕ) (s t : ℝ) : Prop :=
  ∃ V : Matrix (Fin d) (Fin 4) ℂ, ∀ i j, ‖(Vᴴ * V) i j‖ = modulus s t i j

private theorem upper {d : ℕ} {s t : ℝ} (h : Realizable d s t) :
    2 * t^2 ≤ 1 + s^2 := by
  obtain ⟨V, h⟩ := h
  let G := Vᴴ * V
  have hg : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have e (i j : Fin 4) : (G ⊙ Gᵀ) i j = ((modulus s t i j)^2 : ℝ) := by
    change G i j * G j i = _
    have hg' : star (G i j) = G j i := congrFun (congrFun hg.isHermitian.eq j) i
    rw [← hg', Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, ← h]
  have hp := (hg.hadamard hg.transpose).dotProduct_mulVec_nonneg (![1,1,-1,-1] : Fin 4 → ℂ)
  have hp' := (Complex.le_def.mp hp).1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, e] at hp'
  norm_num [modulus] at hp'
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hp'
  linarith

private theorem gram_rank {d : ℕ} (V : Matrix (Fin d) (Fin 4) ℂ) :
    (Vᴴ * V).rank ≤ d :=
  (Matrix.rank_mul_le_right _ _).trans V.rank_le_height

private theorem dimension_three_floor {d : ℕ} {s t : ℝ} (hd : d < 4)
    (h : Realizable d s t) : 1 ≤ s + 2*t := by
  obtain ⟨V, h⟩ := h
  by_contra! hlt
  have hdet := det_ne_zero_of_sum_row_lt_diag (A := Vᴴ * V) (by
    intro i
    simp_rw [h]
    fin_cases i <;> norm_num [modulus, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Fin.sum_univ_four] <;> linarith)
  have hr := Matrix.rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hdet)
  have := gram_rank V
  simp only [Fintype.card_fin] at hr
  omega

private def bloch (x y : ℂ) : Fin 3 → ℝ :=
  ![2*(conj x * y).re, 2*(conj x * y).im, Complex.normSq x - Complex.normSq y]

private theorem bloch_product (x y u v : ℂ) :
    bloch x y ⬝ᵥ bloch u v =
      2 * Complex.normSq (conj x*u + conj y*v) -
        (Complex.normSq x + Complex.normSq y) * (Complex.normSq u + Complex.normSq v) := by
  simp [bloch, dotProduct, Fin.sum_univ_three, Complex.normSq_apply]
  ring

private theorem qubit_branches {s t : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (h : Realizable 2 s t) : 2*t^2 = 1+s^2 ∨ 2*t^2 = 1-s^2 := by
  obtain ⟨V, h⟩ := h
  let B : Matrix (Fin 3) (Fin 4) ℝ := fun k i => bloch (V 0 i) (V 1 i) k
  have hn (i) : Complex.normSq (V 0 i) + Complex.normSq (V 1 i) = 1 := by
    have e := h i i
    simp only [modulus, ite_true, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, Complex.sq_norm] at e
    simpa only [abs_of_nonneg (add_nonneg (Complex.normSq_nonneg (V 0 i)) (Complex.normSq_nonneg (V 1 i)))] using e
  have entry (i j) : (Bᵀ * B) i j = 2*(modulus s t i j)^2 - 1 := by
    change bloch (V 0 i) (V 1 i) ⬝ᵥ bloch (V 0 j) (V 1 j) = _
    rw [bloch_product, hn, hn, one_mul, ← h, Complex.sq_norm]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have dz : (Bᵀ * B).det = 0 := by
    by_contra ha
    have hr := Matrix.rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
    have hr' := (Matrix.rank_mul_le_right Bᵀ B).trans B.rank_le_height
    simp only [Fintype.card_fin] at hr
    omega
  have fact : (Bᵀ * B).det =
      (2*(1-s^2))^2 * (2*(1+s^2-2*t^2)) * (2*(s^2+2*t^2-1)) := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, entry]
    norm_num [modulus, Fin.succAbove, Fin.predAbove, Fin.castSucc, Fin.succ]
    ring
  rw [fact] at dz
  rcases mul_eq_zero.mp dz with h | h
  · have hsq : s^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hs') (by linarith : 0 < 1+s)]
    have hn : (2*(1-s^2))^2 ≠ 0 := by positivity
    have := (mul_eq_zero.mp h).resolve_left hn
    left
    linarith
  · right
    linarith

/-- Four signal columns, with the unused part of each axis put in an orthogonal record. -/
private def axes (a b p q r k : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(a:ℂ), a, p, p; (b:ℂ), -b, ⟨0,q⟩, ⟨0,-q⟩;
     0, 0, r, r; 0, 0, ⟨0,k⟩, ⟨0,-k⟩]

private theorem axes_fit {a b p q r k s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : a^2+b^2=1) (hB : p^2+r^2+(q^2+k^2)=1)
    (hAs : (a^2-b^2)^2=s^2) (hBs : (p^2+r^2-(q^2+k^2))^2=s^2)
    (hC : (a*p)^2+(b*q)^2=t^2) :
    ∀ i j, ‖((axes a b p q r k)ᴴ * axes a b p q r k) i j‖ = modulus s t i j := by
  intro i j
  have hn : 0 ≤ modulus s t i j := by unfold modulus; split_ifs <;> positivity
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [Complex.sq_norm]
  fin_cases i <;> fin_cases j <;>
    norm_num [axes, modulus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Fin.sum_univ_four, Complex.normSq_apply] <;>
    first | linear_combination hC | linear_combination hAs | linear_combination hBs |
      linear_combination (a^2+b^2+1)*hA |
      linear_combination (p^2+r^2+q^2+k^2+1)*hB

private theorem take_three {V : Matrix (Fin 4) (Fin 4) ℂ} {s t : ℝ}
    (h : ∀ i j, ‖(Vᴴ * V) i j‖ = modulus s t i j) (hz : ∀ j, V 3 j = 0) :
    Realizable 3 s t := by
  refine ⟨fun i j => V i.castSucc j, fun i j => ?_⟩
  change ‖∑ l : Fin 3, star (V l.castSucc i) * V l.castSucc j‖ = _
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    Fin.sum_univ_four, hz] using h i j

private theorem take_two {V : Matrix (Fin 4) (Fin 4) ℂ} {s t : ℝ}
    (h : ∀ i j, ‖(Vᴴ * V) i j‖ = modulus s t i j)
    (hz : ∀ j, V 2 j = 0) (hw : ∀ j, V 3 j = 0) : Realizable 2 s t := by
  refine ⟨fun i j => V i.castSucc.castSucc j, fun i j => ?_⟩
  change ‖∑ l : Fin 2, star (V l.castSucc.castSucc i) * V l.castSucc.castSucc j‖ = _
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Fin.sum_univ_four, hz, hw] using h i j

private theorem grow {d : ℕ} {s t : ℝ} (h : Realizable d s t) : Realizable (d+1) s t := by
  obtain ⟨V,h⟩ := h
  refine ⟨Fin.cons (α := fun _ => Fin 4 → ℂ) 0 V, fun i j => ?_⟩
  change ‖∑ l : Fin (d+1), star ((Fin.cons (α := fun _ => Fin 4 → ℂ) 0 V) l i) * ((Fin.cons (α := fun _ => Fin 4 → ℂ) 0 V) l j)‖ = _
  rw [Fin.sum_univ_succ]
  change ‖star (0:ℂ) * 0 + ∑ l : Fin d, star (V l i) * V l j‖ = _
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h i j

private theorem dimensions {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    (2*t^2 = 1+s^2 ∨ 2*t^2 = 1-s^2 → Realizable 2 s t) ∧
    (1 ≤ s+2*t → 2*t^2 ≤ 1+s^2 → Realizable 3 s t) ∧
    (2*t^2 ≤ 1+s^2 → Realizable 4 s t) := by
  let a := Real.sqrt ((1+s)/2)
  let b := Real.sqrt ((1-s)/2)
  have ha : a^2 = (1+s)/2 := Real.sq_sqrt (by linarith)
  have hb : b^2 = (1-s)/2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a^2 := by rw [ha]; linarith
  have hsum : a^2+b^2=1 := by rw [ha,hb]; ring
  have hdiff : a^2-b^2=s := by rw [ha,hb]; ring
  have hmax : a^2*a^2+b^2*b^2=(1+s^2)/2 := by rw [ha,hb]; ring
  have hmin : a^2*b^2+b^2*a^2=(1-s^2)/2 := by rw [ha,hb]; ring
  have qubit : 2*t^2 = 1+s^2 ∨ 2*t^2 = 1-s^2 → Realizable 2 s t := by
    rintro (hp | hm)
    · apply take_two (V := axes a b a b 0 0) (axes_fit hs ht hsum (by norm_num; linarith)
        (by rw [hdiff]) (by simpa using congrArg (·^2) hdiff) (by nlinarith [hmax]))
      all_goals intro j; fin_cases j <;> simp [axes, Complex.ext_iff]
    · apply take_two (V := axes a b b a 0 0) (axes_fit hs ht hsum (by norm_num; linarith)
        (by rw [hdiff]) (by norm_num; linear_combination (b^2-a^2-s)*(-hdiff))
        (by nlinarith [hmin]))
      all_goals intro j; fin_cases j <;> simp [axes, Complex.ext_iff]
  have three (hl : 1 ≤ s+2*t) (hu : 2*t^2 ≤ 1+s^2) : Realizable 3 s t := by
    have hfloor : b^2 ≤ t := by rw [hb]; linarith
    have hnum : 0 ≤ t^2-b^2*b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hfloor) (by positivity : 0 ≤ t+b^2)]
    let p := Real.sqrt ((t^2-b^2*b^2)/a^2)
    have hp := Real.sq_sqrt (div_nonneg hnum ha0.le)
    change p^2 = _ at hp
    have hpc := (eq_div_iff (ne_of_gt ha0)).mp hp
    have hp_le : p^2 ≤ a^2 := by apply le_of_mul_le_mul_right (a := a^2) _ ha0; nlinarith [hmax,hpc]
    let r := Real.sqrt (a^2-p^2)
    have hr : r^2 = a^2-p^2 := Real.sq_sqrt (sub_nonneg.mpr hp_le)
    apply take_three (V := axes a b p b r 0) (axes_fit hs ht hsum (by linarith) (by rw [hdiff])
      (by convert congrArg (·^2) hdiff using 2; linarith) (by nlinarith [hpc]))
    intro j
    fin_cases j <;> simp [axes, Complex.ext_iff]
  refine ⟨qubit, three, fun hu => ?_⟩
  by_cases hl : 1 ≤ s+2*t
  · exact grow (three hl hu)
  have hfloor : t < b^2 := by rw [hb]; linarith
  have hb0 : 0 < b^2 := by linarith
  let q := t/b
  have hbne : b ≠ 0 := by intro he; simp [he] at hb0
  have hq : b*q=t := by dsimp [q]; field_simp
  have hq_le : q^2 ≤ b^2 := by
    apply le_of_mul_le_mul_right (a := b^2) _ hb0
    nlinarith [sq_nonneg (b*q-t), congrArg (·^2) hq,
      mul_nonneg (sub_nonneg.mpr hfloor.le) (by positivity : 0 ≤ b^2+t)]
  let k := Real.sqrt (b^2-q^2)
  have hk : k^2 = b^2-q^2 := Real.sq_sqrt (sub_nonneg.mpr hq_le)
  refine ⟨axes a b 0 q a k, axes_fit hs ht hsum (by linarith) (by rw [hdiff]) ?_ ?_⟩
  · convert congrArg (·^2) hdiff using 2; linarith
  · simp [hq]

private theorem physical {d : ℕ} {s t : ℝ} (h : Realizable d s t) :
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 := by
  obtain ⟨V,h⟩ := h
  let v (i : Fin 4) : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun k => V k i)
  have obs (i j) : ‖inner ℂ (v i) (v j)‖ = modulus s t i j := by
    simpa [v, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, mul_comm] using h i j
  have unit (i) : ‖v i‖ = 1 := by
    have hd := obs i i
    simp [modulus, inner_self_eq_norm_sq_to_K] at hd
    rcases hd with h | h
    · exact h
    · linarith [norm_nonneg (v i)]
  have bounds (i j) : 0 ≤ modulus s t i j ∧ modulus s t i j ≤ 1 := by
    rw [← obs]
    exact ⟨norm_nonneg _, by simpa [unit] using norm_inner_le_norm (𝕜 := ℂ) (v i) (v j)⟩
  have a := bounds 0 1
  have b := bounds 0 2
  norm_num [modulus] at a b
  exact ⟨a.1,a.2,b.1,b.2⟩

private theorem one {s t : ℝ} : Realizable 1 s t ↔ s=1 ∧ t=1 := by
  constructor
  · rintro ⟨V,h⟩
    have unit (i) : ‖V 0 i‖ = 1 := by
      have hd := h i i
      simp [Matrix.mul_apply, modulus] at hd
      nlinarith [norm_nonneg (V 0 i)]
    have a := h 0 1
    have b := h 0 2
    norm_num [Matrix.mul_apply, modulus, norm_mul, unit] at a b
    exact ⟨a.symm,b.symm⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨fun _ _ => 1, fun i j => ?_⟩
    change ‖∑ _ : Fin 1, star (1:ℂ)*1‖ = modulus 1 1 i j
    simp [modulus]

private theorem coincident (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Realizable 2 1 t := by
  let k := Real.sqrt (1-t^2)
  have hk : k^2=1-t^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (by linarith : 0≤1-t) (by linarith : 0≤1+t)])
  have hsq := congrArg (·^2) (show t^2+k^2=1 by linarith)
  let V : Matrix (Fin 2) (Fin 4) ℂ := !![1,1,(t:ℂ),t;0,0,(k:ℂ),k]
  refine ⟨V, fun i j => ?_⟩
  have hn : 0 ≤ modulus 1 t i j := by unfold modulus; split_ifs <;> positivity
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [Complex.sq_norm]
  fin_cases i <;> fin_cases j <;> norm_num [V,modulus,Matrix.mul_apply,
    Fin.sum_univ_two,Complex.normSq_apply] <;> nlinarith only [hsq]

/-- Exact achievable visibility data, including the exceptional qubit branches. -/
def Allowed (d : ℕ) (s t : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    match d with
    | 0 => False
    | 1 => s = 1 ∧ t = 1
    | 2 => s = 1 ∨ 2*t^2 = 1+s^2 ∨ 2*t^2 = 1-s^2
    | 3 => 1 ≤ s+2*t ∧ 2*t^2 ≤ 1+s^2
    | _+4 => 2*t^2 ≤ 1+s^2

/-- Complete fixed-dimension classification from the six environment visibility magnitudes. -/
theorem visibility_iff (d : ℕ) (s t : ℝ) : Realizable d s t ↔ Allowed d s t := by
  constructor
  · intro h
    obtain ⟨hs,hs',ht,ht'⟩ := physical h
    refine ⟨hs,hs',ht,ht',?_⟩
    match d with
    | 0 =>
      obtain ⟨V,h⟩ := h
      simpa [Matrix.mul_apply,modulus] using h 0 0
    | 1 => exact one.mp h
    | 2 => exact or_iff_not_imp_left.mpr (fun he => qubit_branches hs (lt_of_le_of_ne hs' he) h)
    | 3 => exact ⟨dimension_three_floor (by decide) h,upper h⟩
    | _+4 => exact upper h
  · rintro ⟨hs,hs',ht,ht',criterion⟩
    obtain ⟨two,three,four⟩ := dimensions hs hs' ht
    match d with
    | 0 => exact criterion.elim
    | 1 => exact one.mpr criterion
    | 2 =>
      rcases criterion with rfl | hc
      · exact coincident t ht ht'
      · exact two hc
    | 3 => exact three criterion.1 criterion.2
    | n+4 =>
      have initial := four criterion
      induction n with
      | zero => exact initial
      | succ n ih => exact grow (ih criterion)

end D5.S3.Quantum.Measurement.Dephasing.PairedRecordDimension
