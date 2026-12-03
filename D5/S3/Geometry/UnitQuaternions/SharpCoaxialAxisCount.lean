/- GID: D5/S3/Geometry/UnitQuaternions/SharpCoaxialAxisCount
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/SharpCoaxialAxisCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five specified coaxial quaternion lines identify the full equal-norm ambiguity, and every four miss a pair. -/
import D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.SharpCoaxialAxisCount

abbrev Coeff := Fin 6 → ℝ
abbrev Vect := Fin 3 → ℝ

def formMatrix (h : Coeff) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![h 0,h 3,h 4;h 3,h 1,h 5;h 4,h 5,h 2]

def defect (h : Coeff) (n : Vect) : ℝ :=
  let x := n 0
  let y := n 1
  let z := n 2
  x^2*h 0+y^2*h 1+z^2*h 2+2*x*y*h 3+2*x*z*h 4+2*y*z*h 5 -
    (h 0+h 1+h 2)*(x^2+y^2+z^2)

private def defectsLinear (axes : Fin 4 → Vect) : Coeff →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun h i := defect h (axes i)
  map_add' h k := by
    funext i
    simp only [defect, Pi.add_apply]
    ring
  map_smul' r h := by
    funext i
    simp only [defect, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem continuous_formDet : Continuous (fun h : Coeff => (formMatrix h).det) := by
  simp only [Matrix.det_fin_three]
  change Continuous (fun h : Coeff =>
    h 0 * h 1 * h 2 - h 0 * h 5 * h 5 - h 3 * h 3 * h 2 +
      h 3 * h 5 * h 4 + h 4 * h 3 * h 5 - h 4 * h 1 * h 4)
  fun_prop

private theorem formDet_neg (h : Coeff) : (formMatrix (-h)).det = -(formMatrix h).det := by
  have hm : formMatrix (-h) = -formMatrix h := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hm, Matrix.det_neg]
  norm_num

private theorem singular_kernel (axes : Fin 4 → Vect) :
    ∃ h : Coeff, h ≠ 0 ∧ (∀ i, defect h (axes i) = 0) ∧ (formMatrix h).det = 0 := by
  classical
  let L := defectsLinear axes
  let K := LinearMap.ker L
  have hdim : 2 ≤ Module.finrank ℝ K := by
    have hr := L.finrank_range_add_finrank_ker
    have hb := (LinearMap.range L).finrank_le
    have hd : Module.finrank ℝ Coeff = 6 := by simp [Coeff]
    have hc : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    change 2 ≤ Module.finrank ℝ (LinearMap.ker L)
    rw [hd] at hr
    rw [hc] at hb
    omega
  have hpos : 0 < Module.finrank ℝ K := lt_of_lt_of_le (by decide : 0 < 2) hdim
  obtain ⟨a, ha⟩ : ∃ a : K, a ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have ha' : (a : Coeff) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨j, haj⟩ : ∃ j : Fin 6, (a : Coeff) j ≠ 0 := by
    by_contra! H
    exact ha' (funext H)
  -- A second kernel element can be chosen to vanish in the j-th coordinate.
  let e : K →ₗ[ℝ] ℝ := (LinearMap.proj j : Coeff →ₗ[ℝ] ℝ).domRestrict K
  have hlt : Module.finrank ℝ ℝ < Module.finrank ℝ K := by
    rw [Module.finrank_self]
    omega
  have he : LinearMap.ker e ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨b, hbmem, hb⟩ := (LinearMap.ker e).ne_bot_iff.mp he
  have hb' : (b : Coeff) ≠ 0 := fun h => hb (Subtype.ext h)
  have hbj : (b : Coeff) j = 0 := LinearMap.mem_ker.mp hbmem
  let p : ℝ → Coeff := fun t => Real.cos t • (a : Coeff) + Real.sin t • (b : Coeff)
  have hpK (t : ℝ) : p t ∈ K :=
    K.add_mem (K.smul_mem _ a.property) (K.smul_mem _ b.property)
  have hpne (t : ℝ) : p t ≠ 0 := by
    intro hz
    have hj := congrFun hz j
    change Real.cos t * (a : Coeff) j + Real.sin t * (b : Coeff) j = 0 at hj
    rw [hbj, mul_zero, add_zero] at hj
    have hcos : Real.cos t = 0 := (mul_eq_zero.mp hj).resolve_right haj
    have hsin : Real.sin t ≠ 0 := by
      intro hs
      have hh := Real.sin_sq_add_cos_sq t
      rw [hs, hcos] at hh
      norm_num at hh
    have hs : Real.sin t • (b : Coeff) = 0 := by
      simpa [p, hcos] using hz
    exact (smul_eq_zero.mp hs).elim hsin hb'
  have hpcont : Continuous p := by
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  have hp0 : p 0 = (a : Coeff) := by simp [p]
  have hppi : p Real.pi = -(a : Coeff) := by simp [p, Real.cos_pi, Real.sin_pi]
  let f : ℝ → ℝ := fun t => (formMatrix (p t)).det
  have hfcont : Continuous f := continuous_formDet.comp hpcont
  have hfpi : f Real.pi = -f 0 := by
    change (formMatrix (p Real.pi)).det = -(formMatrix (p 0)).det
    rw [hp0, hppi, formDet_neg]
  have hroot : (0 : ℝ) ∈ f '' Set.Icc 0 Real.pi := by
    by_cases h : 0 ≤ f 0
    · exact intermediate_value_Icc' (f := f) Real.pi_pos.le hfcont.continuousOn
        ⟨by rw [hfpi]; exact neg_nonpos.mpr h, h⟩
    · have hn : f 0 ≤ 0 := le_of_not_ge h
      exact intermediate_value_Icc (f := f) Real.pi_pos.le hfcont.continuousOn
        ⟨hn, by rw [hfpi]; exact neg_nonneg.mpr hn⟩
  obtain ⟨t, _, ht⟩ := hroot
  refine ⟨p t, hpne t, ?_, ht⟩
  intro i
  exact congrFun (LinearMap.mem_ker.mp (hpK t)) i

open Matrix

private theorem eigenvalue_pair_nonpos (x y z a b c : ℝ)
    (hdet : x * y * z = 0)
    (hobs : x * (b^2 + c^2) + y * (a^2 + c^2) + z * (a^2 + b^2) = 0)
    (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : x * y ≤ 0 := by
  by_contra! hp
  have hz : z = 0 := (mul_eq_zero.mp hdet).resolve_left hp.ne'
  have hx : x ≠ 0 := by
    intro hx
    simp [hx] at hp
  rw [hz, zero_mul, add_zero] at hobs
  have heq : x^2 * (b^2 + c^2) + (x * y) * (a^2 + c^2) = 0 := by
    linear_combination x * hobs
  have h₁ := mul_nonneg (sq_nonneg x) (add_nonneg (sq_nonneg b) (sq_nonneg c))
  have h₂ := mul_nonneg hp.le (add_nonneg (sq_nonneg a) (sq_nonneg c))
  have hbc : b^2 + c^2 = 0 := by
    apply (mul_eq_zero.mp (show x^2 * (b^2 + c^2) = 0 by linarith)).resolve_left
    exact pow_ne_zero 2 hx
  have hac : a^2 + c^2 = 0 :=
    (mul_eq_zero.mp (show (x * y) * (a^2 + c^2) = 0 by linarith)).resolve_left hp.ne'
  apply hne
  have ha : a^2 = 0 := by linarith [sq_nonneg a, sq_nonneg c]
  have hb : b^2 = 0 := by linarith [sq_nonneg b, sq_nonneg c]
  have hc : c^2 = 0 := by linarith [sq_nonneg a, sq_nonneg c]
  exact ⟨by simpa using ha, by simpa using hb, by simpa using hc⟩

private theorem sqrt_pos_part_mul_eq_zero {x y : ℝ} (h : x * y ≤ 0) :
    Real.sqrt (max x 0) * Real.sqrt (max y 0) = 0 := by
  by_cases hx : x ≤ 0
  · simp [max_eq_right hx]
  · have hy : y ≤ 0 := by
      by_contra! hy
      exact (not_lt_of_ge h) (mul_pos (lt_of_not_ge hx) hy)
    simp [max_eq_right hy]

private theorem diagonal_factors (eig : Vect)
    (hpair : ∀ i j, i ≠ j → eig i * eig j ≤ 0) :
    ∃ p q : Vect, diagonal eig = vecMulVec p p - vecMulVec q q := by
  let p : Vect := fun i => Real.sqrt (max (eig i) 0)
  let q : Vect := fun i => Real.sqrt (max (-eig i) 0)
  refine ⟨p, q, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq, Matrix.sub_apply, vecMulVec_apply, p, q]
    rw [← pow_two, ← pow_two, Real.sq_sqrt (le_max_right (eig i) 0),
      Real.sq_sqrt (le_max_right (-eig i) 0)]
    rcases le_total (eig i) 0 with hi | hi
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
      ring
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      ring
  · simp only [diagonal_apply_ne _ hij, Matrix.sub_apply, vecMulVec_apply, p, q]
    have hneg : (-eig i) * (-eig j) ≤ 0 := by simpa using hpair i j hij
    rw [sqrt_pos_part_mul_eq_zero (hpair i j hij), sqrt_pos_part_mul_eq_zero hneg, sub_zero]

private theorem factor_singular (h : Coeff) (n : Vect) (hn : n ≠ 0)
    (hobs : defect h n = 0) (hdet : (formMatrix h).det = 0) :
    ∃ v w : Vect, ∀ i j, formMatrix h i j = v i * v j - w i * w j := by
  classical
  have hs : (formMatrix h).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [formMatrix]
  let eig : Vect := hs.eigenvalues
  let U : Matrix (Fin 3) (Fin 3) ℝ := hs.eigenvectorUnitary
  have hstar : (↑(star hs.eigenvectorUnitary) : Matrix (Fin 3) (Fin 3) ℝ) = Uᵀ := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have horth : U * Uᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have hspec : formMatrix h = U * diagonal eig * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp, eig, U] using hs.spectral_theorem
  let a : Vect := Uᵀ *ᵥ n
  have hn' : n = U *ᵥ a := by
    symm
    rw [show a = Uᵀ *ᵥ n from rfl, mulVec_mulVec, horth, one_mulVec]
  have ha : ¬ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0) := by
    rintro ⟨ha₀, ha₁, ha₂⟩
    have haz : a = 0 := by
      funext i
      fin_cases i <;> assumption
    apply hn
    rw [hn', haz, mulVec_zero]
  have hnorm : n ⬝ᵥ n = a ⬝ᵥ a := by
    calc
      n ⬝ᵥ n = n ⬝ᵥ (U *ᵥ a) := congrArg (fun x => n ⬝ᵥ x) hn'
      _ = (Uᵀ *ᵥ n) ⬝ᵥ a := by rw [dotProduct_mulVec, mulVec_transpose]
      _ = a ⬝ᵥ a := rfl
  have hquad : n ⬝ᵥ ((formMatrix h) *ᵥ n) = a ⬝ᵥ (diagonal eig *ᵥ a) := by
    rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have htrace : (formMatrix h).trace = ∑ i, eig i := by
    exact hs.trace_eq_sum_eigenvalues
  have hdet' : eig 0 * eig 1 * eig 2 = 0 := by
    rw [hs.det_eq_prod_eigenvalues] at hdet
    simpa [eig, Fin.prod_univ_three, mul_assoc] using hdet
  have hobs' : n ⬝ᵥ (formMatrix h *ᵥ n) = (formMatrix h).trace * (n ⬝ᵥ n) := by
    simp [dotProduct, mulVec, Matrix.trace, Matrix.diag, Fin.sum_univ_three, formMatrix]
    unfold defect at hobs
    dsimp only at hobs
    linear_combination hobs
  rw [hquad, hnorm, htrace] at hobs'
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_three] at hobs'
  have hrelation :
      eig 0 * (a 1^2 + a 2^2) + eig 1 * (a 0^2 + a 2^2) + eig 2 * (a 0^2 + a 1^2) = 0 := by
    linear_combination -hobs'
  have h01 := eigenvalue_pair_nonpos (eig 0) (eig 1) (eig 2) (a 0) (a 1) (a 2)
    hdet' hrelation ha
  have h02 := eigenvalue_pair_nonpos (eig 0) (eig 2) (eig 1) (a 0) (a 2) (a 1)
    (by linear_combination hdet') (by linear_combination hrelation) (by tauto)
  have h12 := eigenvalue_pair_nonpos (eig 1) (eig 2) (eig 0) (a 1) (a 2) (a 0)
    (by linear_combination hdet') (by linear_combination hrelation) (by tauto)
  have hpair : ∀ i j, i ≠ j → eig i * eig j ≤ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact (mul_comm (eig 0) (eig 1)) ▸ h01
    · exact (hij rfl).elim
    · exact h12
    · exact (mul_comm (eig 0) (eig 2)) ▸ h02
    · exact (mul_comm (eig 1) (eig 2)) ▸ h12
    · exact (hij rfl).elim
  obtain ⟨p, q, hpq⟩ := diagonal_factors eig hpair
  refine ⟨U *ᵥ p, U *ᵥ q, fun i j => ?_⟩
  rw [hspec, hpq, mul_sub, sub_mul, mul_vecMulVec, mul_vecMulVec, vecMulVec_mul,
    vecMulVec_mul, vecMul_transpose, vecMul_transpose]
  rfl

open scoped Quaternion
open CoaxialHurwitzFingerprint

/-- Two coordinate lines and three pairwise coordinate bisectors. -/
def five : Fin 5 → Vect := ![![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1]]

private def difference (p q : ℍ[ℝ]) : Coeff :=
  ![p.imI^2-q.imI^2,p.imJ^2-q.imJ^2,p.imK^2-q.imK^2,p.imI*p.imJ-q.imI*q.imJ,
    p.imI*p.imK-q.imI*q.imK,p.imJ*p.imK-q.imJ*q.imK]

private theorem comparison (p q : ℍ[ℝ]) (n : Vect)
    (norm : Quaternion.normSq p = Quaternion.normSq q) (nonzero : Quaternion.normSq p ≠ 0)
    (axis : squared n ≠ 0) : reading (p,n) = reading (q,n) ↔ defect (difference p q) n=0 := by
  have e : p.re^2-q.re^2= -(p.imI^2-q.imI^2 + (p.imJ^2-q.imJ^2) + (p.imK^2-q.imK^2)) := by
    simp only [Quaternion.normSq_def'] at norm
    linarith
  have expand (a : ℍ[ℝ]) :
      reading (a,n)=(2*(a.re^2*squared n+projection a n^2)-
        Quaternion.normSq a * squared n)/(Quaternion.normSq a*squared n) := by
    unfold reading projection squared
    simp [Quaternion.normSq_def']
    ring
  rw [expand,expand,←norm,div_left_inj' (mul_ne_zero nonzero axis)]
  simp [defect,difference,projection,squared]
  constructor
  · intro read
    linear_combination read - (n 0^2+n 1^2+n 2^2)*e
  · intro kernel
    linear_combination kernel + (n 0^2+n 1^2+n 2^2)*e

private theorem five_classifies (p q : ℍ[ℝ]) (norm : Quaternion.normSq p = Quaternion.normSq q)
    (nonzero : Quaternion.normSq p ≠ 0) : (∀ i, reading (p,five i)=reading (q,five i)) ↔ equivalent p q := by
  have measured := (coaxial_fingerprint p nonzero).2.1 q norm
  constructor
  · intro same
    apply measured.1.mp
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact same 0
    · exact same 1
    · exact same 2
    · exact same 3
    · exact same 4
  · exact fun eq i => measured.2.mp eq (five i)

private def completeSignal (v w : Vect) : ℍ[ℝ] :=
  ⟨Real.sqrt (1+squared w),v 0,v 1,v 2⟩

private theorem complete_norm (v w : Vect) :
    Quaternion.normSq (completeSignal v w)=1+squared w+squared v := by
  simp only [Quaternion.normSq_def',completeSignal]
  rw [Real.sq_sqrt (by unfold squared; positivity)]
  unfold squared
  ring

private theorem identify_difference (h : Coeff) (v w : Vect)
    (rep : ∀ i j, formMatrix h i j = v i * v j - w i * w j) :
    difference (completeSignal v w) (completeSignal w v)=h := by
  funext i
  fin_cases i
  · simpa [formMatrix,difference,completeSignal,pow_two] using (rep 0 0).symm
  · simpa [formMatrix,difference,completeSignal,pow_two] using (rep 1 1).symm
  · simpa [formMatrix,difference,completeSignal,pow_two] using (rep 2 2).symm
  · simpa [formMatrix,difference,completeSignal] using (rep 0 1).symm
  · simpa [formMatrix,difference,completeSignal] using (rep 0 2).symm
  · simpa [formMatrix,difference,completeSignal] using (rep 1 2).symm

private theorem zero_if_equivalent (p q : ℍ[ℝ]) (equiv : equivalent p q) : difference p q=0 := by
  rcases equiv with rfl|rfl|rfl|rfl <;> funext i <;> fin_cases i <;> simp [difference]

private theorem energy_ne (n : Vect) (hn : n≠0) : squared n ≠ 0 := by
  intro hz
  unfold squared at hz
  have hx : n 0=0 := by nlinarith [sq_nonneg (n 1),sq_nonneg (n 2),sq_nonneg (n 0)]
  have hy : n 1=0 := by nlinarith [sq_nonneg (n 2),sq_nonneg (n 1)]
  have hz' : n 2=0 := by nlinarith [sq_nonneg (n 1),sq_nonneg (n 0)]
  apply hn
  funext i
  fin_cases i <;> simp_all

private theorem sparse_collision
    (kernel : ∀ axes : Fin 4 → Vect, ∃ h : Coeff, h≠0 ∧ (∀ i, defect h (axes i)=0) ∧ (formMatrix h).det=0)
    (factor : ∀ (h : Coeff) (n : Vect), n≠0 → defect h n=0 → (formMatrix h).det=0 →
      ∃ v w : Vect, ∀ i j, formMatrix h i j=v i*v j-w i*w j)
    (m : ℕ) (bound : m≤4) (axes : Fin m → Vect) (axes_nonzero : ∀ i, axes i≠0) :
    ∃ p q : ℍ[ℝ], Quaternion.normSq p≠0 ∧ Quaternion.normSq p=Quaternion.normSq q ∧
      (∀ i, reading (p,axes i)=reading (q,axes i)) ∧ ¬equivalent p q := by
  let pad (i : Fin 4) : Vect := if hh : i.val<m then axes ⟨i.val,hh⟩ else ![1,0,0]
  have pn (i : Fin 4) : pad i≠0 := by
    unfold pad
    split
    · exact axes_nonzero _
    · intro z
      have e := congrFun z 0
      norm_num at e
  obtain ⟨h,nz,obs,det⟩ := kernel pad
  obtain ⟨v,w,rep⟩ := factor h (pad 0) (pn 0) (obs 0) det
  let p := completeSignal v w
  let q := completeSignal w v
  have equal : Quaternion.normSq p=Quaternion.normSq q := by
    dsimp only [p,q]; rw [complete_norm,complete_norm]; ring
  have nonzero : Quaternion.normSq p≠0 := by
    dsimp only [p]; rw [complete_norm]; unfold squared; positivity
  have actual : difference p q=h := identify_difference _ _ _ rep
  refine ⟨p,q,nonzero,equal,?_,fun eq => nz (actual.symm.trans (zero_if_equivalent p q eq))⟩
  intro i
  apply (comparison p q _ equal nonzero (energy_ne _ (axes_nonzero i))).mpr
  rw [actual]
  have probe : pad ⟨i.val,lt_of_lt_of_le i.isLt bound⟩=axes i := by simp [pad,i.isLt]
  rw [←probe]
  exact obs _

/-- A fixed five-line design identifies the complete sign/conjugation class at common nonzero
norm, while every fixed design of at most four nonzero lines identifies two different classes. -/
def axisCountLaw {m : ℕ} (axes : Fin m → Vect) (read : ℍ[ℝ] × Vect → ℝ) : Prop :=
  (∀ p q : ℍ[ℝ], Quaternion.normSq p≠0 → Quaternion.normSq p=Quaternion.normSq q →
    ((∀ i, read (p,five i)=read (q,five i)) ↔ equivalent p q)) ∧
  (m≤4 → (∀ i, axes i≠0) → ∃ p q : ℍ[ℝ], Quaternion.normSq p≠0 ∧
    Quaternion.normSq p=Quaternion.normSq q ∧ (∀ i, read (p,axes i)=read (q,axes i)) ∧
    ¬equivalent p q)

/-- Five explicitly mounted real coaxial directions attain the minimum for fixed, noiseless
observations of a nonzero equal-norm quaternion signal up to sign and conjugation. -/
theorem sharp_axis_count (m : ℕ) (axes : Fin m → Vect) : axisCountLaw axes reading :=
  ⟨fun p q nz norm => five_classifies p q norm nz,
    fun bound nz => sparse_collision singular_kernel factor_singular m bound axes nz⟩

end D5.S3.Geometry.UnitQuaternions.SharpCoaxialAxisCount
