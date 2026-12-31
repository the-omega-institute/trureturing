/- GID: D5/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/QuaternionicHadamards/FrequencyAxes
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.RingTheory.RootsOfUnity.Complex, mathlib/module/Mathlib.Analysis.Real.Cardinality]
   utility: none
   digest: Exact conjugate-frequency quaternionic Hadamard matrices and continuum inequivalent genuinely noncommuting families at every order at least four. -/

import Mathlib.Algebra.Quaternion
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Real.Cardinality

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Quaternion Finset
open scoped BigOperators
noncomputable section
namespace D5.S3.Quantum.AURICOmega.QuaternionicHadamards.FrequencyAxes

def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

def wave (n m : ℕ) (k : ℤ) : ℂ := root n ^ ((m:ℤ)*k)

theorem root_primitive {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn

theorem root_ne_zero {n : ℕ} (hn : n ≠ 0) : root n ≠ 0 :=
  (root_primitive hn).ne_zero hn

theorem root_norm {n : ℕ} (hn : n ≠ 0) : ‖root n‖ = 1 :=
  (root_primitive hn).norm'_eq_one hn

theorem wave_norm {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : ℤ) :
    ‖wave n m k‖ = 1 := by
  simp [wave, norm_zpow, root_norm hn]

theorem wave_add {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k l : ℤ) :
    wave n m (k+l) = wave n m k * wave n m l := by
  simp [wave, mul_add, zpow_add₀ (root_ne_zero hn)]

theorem wave_conj {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : ℤ) :
    (starRingEnd ℂ) (wave n m k) = wave n m (-k) := by
  rw [← Complex.inv_eq_conj (wave_norm hn m k)]
  simp [wave, mul_neg, zpow_neg]

theorem wave_sum {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    (∑ m ∈ range n, wave n m k) = if (n:ℤ) ∣ k then (n:ℂ) else 0 := by
  have hpow : (root n ^ k)^n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [(root_primitive hn).pow_eq_one, one_zpow]
  have hterm (m : ℕ) : wave n m k = (root n ^ k)^m := by
    rw [wave, mul_comm, zpow_mul, zpow_natCast]
  simp_rw [hterm]
  by_cases h : (n:ℤ) ∣ k
  · have he := ((root_primitive hn).zpow_eq_one_iff_dvd k).2 h
    simp [h,he]
  · have he : root n ^ k ≠ 1 := fun he => h (((root_primitive hn).zpow_eq_one_iff_dvd k).1 he)
    rw [ite_eq_right h]
    have hh := geom_sum_mul (root n ^ k) n
    rw [hpow, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr he)

def C (n m : ℕ) (k : ℤ) : ℝ := (wave n m k).re
def S (n m : ℕ) (k : ℤ) : ℝ := (wave n m k).im

theorem C_sq_add_S_sq {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : ℤ) :
    C n m k ^ 2 + S n m k ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (wave n m k)
  rw [wave_norm hn, Complex.normSq_apply] at h
  simpa [C,S,pow_two] using h

private theorem re_sum_wave {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    (∑ m ∈ range n, C n m k) = if (n:ℤ) ∣ k then (n:ℝ) else 0 := by
  have h := congrArg Complex.re (wave_sum hn k)
  rw [Complex.re_sum] at h
  split_ifs at h ⊢ <;> simpa [C] using h

private theorem im_sum_wave {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    (∑ m ∈ range n, S n m k) = 0 := by
  have h := congrArg Complex.im (wave_sum hn k)
  rw [Complex.im_sum] at h
  split_ifs at h <;> simpa [S] using h

private theorem C_add {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k l : ℤ) :
    C n m (k+l) = C n m k*C n m l - S n m k*S n m l := by
  simp [C,S,wave_add hn,Complex.mul_re]
private theorem S_add {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k l : ℤ) :
    S n m (k+l) = C n m k*S n m l + S n m k*C n m l := by
  simp [C,S,wave_add hn,Complex.mul_im]
private theorem C_neg {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : ℤ) :
    C n m (-k) = C n m k := by simp [C,←wave_conj hn]
private theorem S_neg {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : ℤ) :
    S n m (-k) = - S n m k := by simp [S,←wave_conj hn]

theorem scalar_grams {n : ℕ} (hn : n ≠ 0) (k l : ℤ) :
    let d : ℝ := if (n:ℤ) ∣ k-l then n else 0
    let e : ℝ := if (n:ℤ) ∣ k+l then n else 0
    (∑ m ∈ range n, C n m k*C n m l) = (d+e)/2 ∧
    (∑ m ∈ range n, S n m k*S n m l) = (d-e)/2 ∧
    (∑ m ∈ range n, C n m k*S n m l) = 0 ∧
    (∑ m ∈ range n, S n m k*C n m l) = 0 := by
  have h1 := re_sum_wave hn (k+l)
  simp_rw [C_add hn, sum_sub_distrib] at h1
  have h2 := re_sum_wave hn (k-l)
  simp_rw [sub_eq_add_neg k l, C_add hn, C_neg hn, S_neg hn, mul_neg,
    sub_neg_eq_add, sum_add_distrib] at h2
  have h3 := im_sum_wave hn (k+l)
  simp_rw [S_add hn, sum_add_distrib] at h3
  have h4 := im_sum_wave hn (k-l)
  simp_rw [sub_eq_add_neg k l, S_add hn, C_neg hn, S_neg hn, mul_neg,
    sum_add_distrib, sum_neg_distrib] at h4
  dsimp
  rw [← sub_eq_add_neg] at h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def entry (n m k : ℕ) (axis : ℕ → ℍ[ℝ]) : ℍ[ℝ] :=
  C n m k • (1 : ℍ[ℝ]) + S n m k • axis k

theorem entry_norm {n : ℕ} (hn : n ≠ 0) (m k : ℕ) (axis : ℕ → ℍ[ℝ])
    (hp : (axis k).re = 0) (hu : normSq (axis k) = 1) :
    normSq (entry n m k axis) = 1 := by
  rw [entry, normSq_add, normSq_smul, normSq_smul, map_one, hu]
  have h := C_sq_add_S_sq hn m k
  have hz : ((C n m k • (1 : ℍ[ℝ])) * star (S n m k • axis k)).re = 0 := by
    rw [Quaternion.star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    simp [hp, QuaternionAlgebra.re_smul]
  rw [hz]
  linarith

theorem entry_product (n m k l : ℕ) (axis : ℕ → ℍ[ℝ]) (hp : (axis k).re = 0) :
    star (entry n m k axis) * entry n m l axis =
      (C n m k * C n m l) • (1 : ℍ[ℝ]) +
      (C n m k * S n m l) • axis l -
      (S n m k * C n m l) • axis k -
      (S n m k * S n m l) • (axis k * axis l) := by
  simp only [entry, star_add, Quaternion.star_smul, star_one, Quaternion.star_eq_neg.mpr hp,
    smul_neg, add_mul, mul_add, neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one]
  simp only [smul_add, smul_neg, smul_smul, mul_comm (C n m (l:ℤ)) (C n m (k:ℤ)),
    mul_comm (C n m (l:ℤ)) (S n m (k:ℤ)), mul_comm (S n m (l:ℤ)) (C n m (k:ℤ)),
    mul_comm (S n m (l:ℤ)) (S n m (k:ℤ))]
  abel

theorem column_gram {n : ℕ} (hn : n ≠ 0) (axis : ℕ → ℍ[ℝ])
    (hp : ∀ k, (axis k).re = 0) (hu : ∀ k, normSq (axis k) = 1)
    (ha : ∀ k l : ℕ, k < n → l < n → (n:ℤ) ∣ ((k:ℤ)+(l:ℤ)) → axis k = axis l)
    (k l : ℕ) (hk : k < n) (hl : l < n) :
    (∑ m ∈ range n, star (entry n m k axis) * entry n m l axis) =
      if k = l then (n : ℍ[ℝ]) else 0 := by
  by_cases hkl : k=l
  · subst l
    simp [Quaternion.star_mul_self, entry_norm hn _ _ _ (hp k) (hu k)]
  · rw [ite_eq_right hkl]
    have hd : ¬ (n:ℤ) ∣ ((k:ℤ)-(l:ℤ)) := by
      intro h
      have h' : ((k:ℤ)-(l:ℤ)).natAbs < (n:ℤ).natAbs := by omega
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h h'
      omega
    have ⟨hcc,hss,hcs,hsc⟩ := scalar_grams hn (k:ℤ) (l:ℤ)
    simp only [entry_product n _ k l axis (hp k), sum_add_distrib, sum_sub_distrib,
      ← sum_smul, hcc, hss, hcs, hsc, ite_eq_right hd, zero_smul, add_zero, sub_zero]
    by_cases he : (n:ℤ) ∣ ((k:ℤ)+(l:ℤ))
    · have hh := ha k l hk hl he
      have hsq : axis l * axis l = -(1:ℍ[ℝ]) := by
        have hs := Quaternion.star_mul_self (axis l)
        rw [Quaternion.star_eq_neg.mpr (hp l), neg_mul, hu l, Quaternion.coe_one] at hs
        exact neg_eq_iff_eq_neg.mp hs
      simp [he,hh,hsq,smul_neg,neg_div]
    · simp [he]

def qmat (n : ℕ) (axis : ℕ → ℍ[ℝ]) : Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  fun m k => entry n m k axis

theorem qmat_gram {n : ℕ} (hn : n ≠ 0) (axis : ℕ → ℍ[ℝ])
    (hp : ∀ k, (axis k).re = 0) (hu : ∀ k, normSq (axis k) = 1)
    (ha : ∀ k l : ℕ, k < n → l < n → (n:ℤ) ∣ ((k:ℤ)+(l:ℤ)) → axis k = axis l) :
    (qmat n axis).conjTranspose * qmat n axis =
      Matrix.diagonal (fun _ => (n:ℍ[ℝ])) := by
  apply Matrix.ext
  intro k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qmat]
  have hs := Fin.sum_univ_eq_sum_range
    (fun m : ℕ => star (entry n m (k:ℕ) axis) * entry n m (l:ℕ) axis) n
  calc
    _ = ∑ m ∈ range n, star (entry n m (k:ℕ) axis) * entry n m (l:ℕ) axis := hs
    _ = _ := by
      rw [Matrix.diagonal_apply]
      simpa [Fin.ext_iff] using column_gram hn axis hp hu ha k l k.isLt l.isLt

def iAxis : ℍ[ℝ] := ⟨0,1,0,0⟩
def jAxis (t s : ℝ) : ℍ[ℝ] := ⟨0,t,s,0⟩

def chosenAxes (n : ℕ) (t s : ℝ) (k : ℕ) : ℍ[ℝ] :=
  if k = 2 ∨ k = n-2 then jAxis t s else iAxis

theorem chosenAxes_pure (n : ℕ) (t s : ℝ) (k : ℕ) :
    (chosenAxes n t s k).re = 0 := by
  unfold chosenAxes
  split <;> rfl

theorem chosenAxes_norm (n : ℕ) (t s : ℝ) (h : t^2+s^2=1) (k : ℕ) :
    normSq (chosenAxes n t s k) = 1 := by
  unfold chosenAxes
  split <;> simp [iAxis,jAxis,Quaternion.normSq_def',h]

private theorem conjugate_indices {n k l : ℕ} (_hn : n ≠ 0) (hk : k<n) (hl:l<n)
    (h : (n:ℤ) ∣ ((k:ℤ)+(l:ℤ))) : k+l=0 ∨ k+l=n := by
  by_cases hlt : k+l<n
  · left
    have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ (k:ℤ)+(l:ℤ))
      (by omega : (k:ℤ)+(l:ℤ)<(n:ℤ)) h
    omega
  · right
    have hd : (n:ℤ) ∣ ((k:ℤ)+(l:ℤ))-(n:ℤ) := dvd_sub h (dvd_refl _)
    have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ (k:ℤ)+(l:ℤ)-(n:ℤ))
      (by omega : (k:ℤ)+(l:ℤ)-(n:ℤ)<(n:ℤ)) hd
    omega

theorem chosenAxes_compatible {n : ℕ} (hn : 5≤n) (t s:ℝ)
    (k l:ℕ) (hk:k<n) (hl:l<n) (hd:(n:ℤ) ∣ ((k:ℤ)+(l:ℤ))) :
    chosenAxes n t s k = chosenAxes n t s l := by
  obtain h | h := conjugate_indices (by omega : n ≠ 0) hk hl hd
  · have hk' : k=l := by omega
    rw [hk']
  · have he : (k=2 ∨ k=n-2) ↔ (l=2 ∨ l=n-2) := by omega
    simp [chosenAxes, he]

def family (n : ℕ) (t s : ℝ) := qmat n (chosenAxes n t s)

theorem family_gram {n : ℕ} (hn : 5≤n) (t s : ℝ) (h:t^2+s^2=1) :
    (family n t s).conjTranspose * family n t s = Matrix.diagonal (fun _ => (n:ℍ[ℝ])) :=
  qmat_gram (by omega) _ (chosenAxes_pure n t s) (chosenAxes_norm n t s h)
    (chosenAxes_compatible hn t s)

theorem family_unit {n : ℕ} (hn : 5≤n) (t s : ℝ) (h:t^2+s^2=1)
    (m k : Fin n) : normSq (family n t s m k) = 1 :=
  entry_norm (by omega) m k _ (chosenAxes_pure n t s k) (chosenAxes_norm n t s h k)

theorem family_dephased {n : ℕ} (hn : 0<n) (t s : ℝ) (m k : Fin n) :
    family n t s ⟨0,hn⟩ k = 1 ∧ family n t s m ⟨0,hn⟩ = 1 := by
  constructor <;> simp [family,qmat,entry,C,S,wave]

theorem sine_nonzero {n k : ℕ} (hn : 0<n) (hk : 0<k) (hkn : 2*k<n) :
    S n 1 (k:ℤ) ≠ 0 := by
  intro h
  have hw : wave n 1 (k:ℤ) = (starRingEnd ℂ) (wave n 1 (k:ℤ)) := by
    apply Complex.ext
    · simp
    · simp [Complex.conj_im]
      change S n 1 (k:ℤ) = -S n 1 (k:ℤ)
      rw [h,neg_zero]
  have he : root n ^ (k:ℤ) = (root n ^ (k:ℤ))⁻¹ := by
    rw [Complex.inv_eq_conj (by simpa [wave] using wave_norm (by omega : n ≠ 0) 1 (k:ℤ))]
    simpa [wave] using hw
  have hz : root n ^ ((k:ℤ)+(k:ℤ)) = 1 := by
    rw [zpow_add₀ (root_ne_zero (by omega : n ≠ 0)), he]
    -- use nonzero because the Fourier root has norm one
    rw [← he]
    calc
      root n ^ (k:ℤ) * root n ^ (k:ℤ) = root n ^ (k:ℤ) * (root n ^ (k:ℤ))⁻¹ := by nth_rw 2 [he]
      _ = 1 := mul_inv_cancel₀ (zpow_ne_zero _ (root_ne_zero (by omega : n ≠ 0)))
  have hd := ((root_primitive (by omega : n ≠ 0)).zpow_eq_one_iff_dvd _).1 hz
  have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ (k:ℤ)+(k:ℤ))
    (by omega : (k:ℤ)+(k:ℤ)<(n:ℤ)) hd
  omega

def crossRatio {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (r s k l : Fin n) : ℝ :=
  (H r k * star (H s k) * H s l * star (H r l)).re

theorem re_mul_comm (a b : ℍ[ℝ]) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

theorem re_unit_conj (a x : ℍ[ℝ]) (ha : normSq a = 1) :
    (a*x*star a).re = x.re := by
  rw [re_mul_comm (a*x) (star a), ←mul_assoc, Quaternion.star_mul_self, ha,
    Quaternion.coe_one, one_mul]

def monomialAction {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (p q : Fin n ≃ Fin n) (a b : Fin n → ℍ[ℝ]) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] := fun r k => a r * H (p r) (q k) * b k

theorem crossRatio_invariant {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (p q : Fin n ≃ Fin n) (a b : Fin n → ℍ[ℝ])
    (ha : ∀ r, normSq (a r) = 1) (hb : ∀ k, normSq (b k) = 1)
    (r s k l : Fin n) :
    crossRatio (monomialAction H p q a b) r s k l = crossRatio H (p r) (p s) (q k) (q l) := by
  have hL (u x : ℍ[ℝ]) (hu : normSq u=1) : u*(star u*x)=x := by
    rw [←mul_assoc, Quaternion.self_mul_star, hu, Quaternion.coe_one, one_mul]
  have hR (u x : ℍ[ℝ]) (hu : normSq u=1) : star u*(u*x)=x := by
    rw [←mul_assoc, Quaternion.star_mul_self, hu, Quaternion.coe_one, one_mul]
  unfold crossRatio monomialAction
  simp only [star_mul, mul_assoc, hL _ _ (hb k), hL _ _ (hb l), hR _ _ (ha s)]
  simpa only [mul_assoc] using re_unit_conj (a r)
    (H (p r) (q k) * star (H (p s) (q k)) * H (p s) (q l) * star (H (p r) (q l))) (ha r)

theorem family_entry_one {n : ℕ} (hn : 5≤n) (t s : ℝ) :
    family n t s ⟨1,by omega⟩ ⟨1,by omega⟩ =
      C n 1 1 • (1:ℍ[ℝ]) + S n 1 1 • iAxis := by
  have h : (1:ℕ) ≠ n-2 := by omega
  simp [family,qmat,entry,chosenAxes,h]

theorem family_entry_two {n : ℕ} (hn : 5≤n) (t s : ℝ) :
    family n t s ⟨1,by omega⟩ ⟨2,by omega⟩ =
      C n 1 2 • (1:ℍ[ℝ]) + S n 1 2 • jAxis t s := by
  simp [family,qmat,entry,chosenAxes]

theorem family_noncommuting {n : ℕ} (hn : 5≤n) (t s : ℝ) (hs:s≠0) :
    let x := family n t s ⟨1,by omega⟩ ⟨1,by omega⟩
    let y := family n t s ⟨1,by omega⟩ ⟨2,by omega⟩
    x*y ≠ y*x := by
  dsimp
  rw [family_entry_one hn, family_entry_two hn]
  intro h
  have hs1 := sine_nonzero (n:=n) (k:=1) (by omega) (by omega) (by omega)
  have hs2 := sine_nonzero (n:=n) (k:=2) (by omega) (by omega) (by omega)
  have hK := congrArg QuaternionAlgebra.imK h
  simp [iAxis,jAxis,QuaternionAlgebra.imK_add,
    QuaternionAlgebra.imK_smul] at hK
  have hpro : S n 1 1 * (S n 1 2 * s) ≠ 0 := mul_ne_zero (by simpa using hs1) (mul_ne_zero (by simpa using hs2) hs)
  apply hpro
  linarith

theorem family_crossRatio {n : ℕ} (hn : 5≤n) (t s : ℝ) :
    crossRatio (family n t s) ⟨1,by omega⟩ ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ =
      C n 1 1 * C n 1 2 + t*S n 1 1*S n 1 2 := by
  unfold crossRatio
  rw [(family_dephased (by omega) t s ⟨1,by omega⟩ ⟨1,by omega⟩).1,
    (family_dephased (by omega) t s ⟨1,by omega⟩ ⟨2,by omega⟩).1,
    star_one, mul_one, mul_one, family_entry_one hn, family_entry_two hn]
  simp [iAxis,jAxis,QuaternionAlgebra.re_add,
    QuaternionAlgebra.re_smul,QuaternionAlgebra.imI_smul,QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul]
  ring

theorem family_crossRatio_injective {n : ℕ} (hn : 5≤n) (t s t' s' : ℝ)
    (h : crossRatio (family n t s) ⟨1,by omega⟩ ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ =
      crossRatio (family n t' s') ⟨1,by omega⟩ ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩) :
      t=t' := by
  rw [family_crossRatio hn, family_crossRatio hn] at h
  have h1 : S n 1 1 ≠ 0 := by simpa using sine_nonzero (n:=n) (k:=1) (by omega) (by omega) (by omega)
  have h2 : S n 1 2 ≠ 0 := by simpa using sine_nonzero (n:=n) (k:=2) (by omega) (by omega) (by omega)
  have hc : (t-t')*(S n 1 1*S n 1 2)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (mul_ne_zero h1 h2))

def monomialEquivalent {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℍ[ℝ]) : Prop :=
  ∃ (p q : Fin n ≃ Fin n) (a b : Fin n → ℍ[ℝ]),
    (∀ r, normSq (a r)=1) ∧ (∀ k, normSq (b k)=1) ∧
      K = monomialAction H p q a b

def allCrossRatios {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) : Set ℝ :=
  Set.range (fun x : (Fin n × Fin n × Fin n × Fin n) =>
    crossRatio H x.1 x.2.1 x.2.2.1 x.2.2.2)

theorem crossRatios_finite {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (allCrossRatios H).Finite := Set.finite_range _

theorem equivalent_parameters_finite {n : ℕ} (hn : 5≤n)
    (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    {t : ℝ | ∃ s, monomialEquivalent H (family n t s)}.Finite := by
  apply Set.Finite.of_injOn (f:=fun t : ℝ => C n 1 1*C n 1 2 + t*S n 1 1*S n 1 2)
      (t:=allCrossRatios H) _ _ (crossRatios_finite H)
  · intro t ht
    obtain ⟨s,p,q,a,b,ha,hb,he⟩ := ht
    refine ⟨(p ⟨1,by omega⟩,p ⟨0,by omega⟩,q ⟨1,by omega⟩,q ⟨2,by omega⟩),?_⟩
    have hh := family_crossRatio hn t s
    rw [he, crossRatio_invariant H p q a b ha hb] at hh
    exact hh
  · intro a _ b _ hab
    apply family_crossRatio_injective (n:=n) hn a 0 b 0
    rw [family_crossRatio hn, family_crossRatio hn]
    exact hab

def realFamily (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℍ[ℝ] :=
    family n t (Real.sqrt (1-t^2))

private theorem realFamily_parameter {t : ℝ} (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
    t^2 + (Real.sqrt (1-t^2))^2=1 ∧ Real.sqrt (1-t^2) ≠ 0 := by
  have h := mul_pos (show 0<t+1 by linarith [ht.1]) (show 0<1-t by linarith [ht.2])
  have hp : 0<1-t^2 := by nlinarith
  exact ⟨by rw [Real.sq_sqrt hp.le]; ring, ne_of_gt (Real.sqrt_pos.mpr hp)⟩

theorem realFamily_qhm {n : ℕ} (hn : 5≤n) (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
    (realFamily n t).conjTranspose * realFamily n t = Matrix.diagonal (fun _ => (n:ℍ[ℝ])) ∧
    (∀ m k, normSq (realFamily n t m k)=1) ∧
    (∀ m k, realFamily n t ⟨0,by omega⟩ k = 1 ∧ realFamily n t m ⟨0,by omega⟩=1) ∧
    (realFamily n t ⟨1,by omega⟩ ⟨1,by omega⟩ * realFamily n t ⟨1,by omega⟩ ⟨2,by omega⟩ ≠
      realFamily n t ⟨1,by omega⟩ ⟨2,by omega⟩ * realFamily n t ⟨1,by omega⟩ ⟨1,by omega⟩) := by
  obtain ⟨hunit,hne⟩ := realFamily_parameter ht
  exact ⟨family_gram hn _ _ hunit, family_unit hn _ _ hunit,
    family_dephased (by omega) _ _, family_noncommuting hn _ _ hne⟩

theorem no_finite_cover {n : ℕ} (hn : 5≤n)
    (Hs : Set (Matrix (Fin n) (Fin n) ℍ[ℝ])) (hHs : Hs.Finite) :
    ∃ t ∈ Set.Ioo (-1:ℝ) 1, ∀ H ∈ Hs, ¬ monomialEquivalent H (realFamily n t) := by
  let T (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) := {t : ℝ | ∃ s, monomialEquivalent H (family n t s)}
  have hT : (⋃ H ∈ Hs, T H).Finite := hHs.biUnion fun H _ => equivalent_parameters_finite hn H
  by_contra! h
  have hs : Set.Ioo (-1:ℝ) 1 ⊆ ⋃ H ∈ Hs, T H := by
    intro t ht
    obtain ⟨H,hH,he⟩ := h t ht
    exact Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr ⟨hH,Real.sqrt (1-t^2),he⟩⟩
  exact (Set.Ioo_infinite (by norm_num : (-1:ℝ)<1)) (hT.subset hs)

/-- Chterental–Đoković (2007), Theorem 4.1, special family at a=i and b=t+s j. -/
def fourB (t s:ℝ) : ℍ[ℝ] := ⟨t,0,s,0⟩
def fourX (t s:ℝ) : ℍ[ℝ] := ⟨-(1+t)/2,-(1-t)/2,-s/2,s/2⟩
def fourZ (t s:ℝ) : ℍ[ℝ] := ⟨-(1-t)/2,-(1+t)/2,s/2,-s/2⟩
def fourY (t s:ℝ) : ℍ[ℝ] := ⟨-(1+t)/2,(1-t)/2,-s/2,-s/2⟩
def fourW (t s:ℝ) : ℍ[ℝ] := ⟨-(1-t)/2,(1+t)/2,s/2,s/2⟩
def fourFamily (t s : ℝ) : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
  !![1,1,1,1;
    1,-1,fourB t s,-fourB t s;
    1,iAxis,fourX t s,fourZ t s;
    1,-iAxis,fourY t s,fourW t s]

theorem fourFamily_unit (t s : ℝ) (h : t^2+s^2=1) (m k : Fin 4) :
    normSq (fourFamily t s m k)=1 := by
  fin_cases m <;> fin_cases k <;>
    simp [fourFamily,fourB,fourX,fourY,fourZ,fourW,iAxis,Quaternion.normSq_def'] <;>
    nlinarith

set_option maxHeartbeats 2000000 in
theorem fourFamily_gram (t s : ℝ) (h : t^2+s^2=1) :
    (fourFamily t s).conjTranspose * fourFamily t s = Matrix.diagonal (fun _ => (4:ℍ[ℝ])) := by
  apply Matrix.ext
  intro k l
  fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,fourFamily] <;>
    apply QuaternionAlgebra.ext <;>
    simp [fourB,fourX,fourY,fourZ,fourW,iAxis,QuaternionAlgebra.re_ofNat,
      QuaternionAlgebra.imI_ofNat,QuaternionAlgebra.imJ_ofNat,QuaternionAlgebra.imK_ofNat] <;>
    nlinarith

theorem fourFamily_dephased (t s : ℝ) (m k : Fin 4) :
    fourFamily t s 0 k=1 ∧ fourFamily t s m 0=1 := by
  fin_cases k <;> fin_cases m <;> simp [fourFamily]

theorem fourFamily_noncommuting (t s : ℝ) (hs:s≠0) :
    fourFamily t s 2 1 * fourFamily t s 1 2 ≠ fourFamily t s 1 2 * fourFamily t s 2 1 := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp [fourFamily,fourB,iAxis] at hk
  apply hs
  linarith

theorem fourFamily_crossRatio (t s:ℝ) : crossRatio (fourFamily t s) 1 0 2 0 = t := by
  simp [crossRatio,fourFamily,fourB]

theorem four_equivalent_parameters_finite (H : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) :
    {t : ℝ | ∃ s, monomialEquivalent H (fourFamily t s)}.Finite := by
  apply Set.Finite.of_injOn (f:=id) (t:=allCrossRatios H) _ (fun _ _ _ _ h => h) (crossRatios_finite H)
  intro t ht
  obtain ⟨s,p,q,a,b,ha,hb,he⟩ := ht
  refine ⟨(p 1,p 0,q 2,q 0),?_⟩
  have hh := fourFamily_crossRatio t s
  rw [he, crossRatio_invariant H p q a b ha hb] at hh
  exact hh

def realFourFamily (t : ℝ) : Matrix (Fin 4) (Fin 4) ℍ[ℝ] :=
    fourFamily t (Real.sqrt (1-t^2))

theorem realFourFamily_qhm (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
    (realFourFamily t).conjTranspose * realFourFamily t = Matrix.diagonal (fun _ => (4:ℍ[ℝ])) ∧
    (∀ m k, normSq (realFourFamily t m k)=1) ∧
    (∀ m k, realFourFamily t 0 k = 1 ∧ realFourFamily t m 0=1) ∧
    (realFourFamily t 2 1 * realFourFamily t 1 2 ≠ realFourFamily t 1 2 * realFourFamily t 2 1) := by
  obtain ⟨hunit,hne⟩ := realFamily_parameter ht
  exact ⟨fourFamily_gram _ _ hunit, fourFamily_unit _ _ hunit,
    fourFamily_dephased _ _, fourFamily_noncommuting _ _ hne⟩

theorem four_no_finite_cover
    (Hs : Set (Matrix (Fin 4) (Fin 4) ℍ[ℝ])) (hHs : Hs.Finite) :
    ∃ t ∈ Set.Ioo (-1:ℝ) 1, ∀ H ∈ Hs, ¬ monomialEquivalent H (realFourFamily t) := by
  let T (H : Matrix (Fin 4) (Fin 4) ℍ[ℝ]) := {t : ℝ | ∃ s, monomialEquivalent H (fourFamily t s)}
  have hT : (⋃ H ∈ Hs, T H).Finite := hHs.biUnion fun H _ => four_equivalent_parameters_finite H
  by_contra! h
  have hs : Set.Ioo (-1:ℝ) 1 ⊆ ⋃ H ∈ Hs, T H := by
    intro t ht
    obtain ⟨H,hH,he⟩ := h t ht
    exact Set.mem_iUnion.mpr ⟨H,Set.mem_iUnion.mpr ⟨hH,Real.sqrt (1-t^2),he⟩⟩
  exact (Set.Ioo_infinite (by norm_num : (-1:ℝ)<1)) (hT.subset hs)

open scoped Cardinal

theorem monomial_crossRatios_eq {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (h : monomialEquivalent H K) : allCrossRatios K = allCrossRatios H := by
  obtain ⟨p,q,a,b,ha,hb,rfl⟩ := h
  ext x
  constructor
  · rintro ⟨⟨r,s,k,l⟩, hx⟩
    refine ⟨(p r,p s,q k,q l),?_⟩
    simpa only [crossRatio_invariant H p q a b ha hb] using hx
  · rintro ⟨⟨r,s,k,l⟩, hx⟩
    refine ⟨(p.symm r,p.symm s,q.symm k,q.symm l),?_⟩
    simpa only [crossRatio_invariant H p q a b ha hb, Equiv.apply_symm_apply] using hx

private theorem continuum_range_of_finite_fibres {α β : Type} (f : α → β)
    (hα : Cardinal.mk α = 𝔠) (hf : ∀ b : β, (f ⁻¹' {b}).Finite) :
    Cardinal.mk (Set.range f) = 𝔠 := by
  let g : α → Set.range f := fun a => ⟨f a,⟨a,rfl⟩⟩
  have hsmall (b : Set.range f) : Cardinal.mk (g ⁻¹' {b}) ≤ ℵ₀ := by
    apply Cardinal.le_aleph0_iff_set_countable.mpr
    apply Set.Finite.countable
    apply (hf b.val).subset
    intro a ha
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp ha)
  have hlow := (Cardinal.mk_le_mk_mul_of_mk_preimage_le g hsmall).trans
    (Cardinal.mul_le_max_of_aleph0_le_right (a:=Cardinal.mk (Set.range f)) (b:=ℵ₀) le_rfl)
  rw [hα, le_max_iff] at hlow
  exact le_antisymm ((Cardinal.mk_range_le (f:=f)).trans_eq hα)
    (hlow.resolve_right (not_le.mpr Cardinal.aleph0_lt_continuum))

/-- An injective real cross-ratio coordinate forces continuum many distinct finite invariant sets. -/
theorem continuum_crossRatio_image {α : Type} {n : ℕ}
    (fam : α → Matrix (Fin n) (Fin n) ℍ[ℝ]) (g : α → ℝ)
    (hα : Cardinal.mk α = 𝔠) (hg : Function.Injective g)
    (hm : ∀ a, g a ∈ allCrossRatios (fam a)) :
    Cardinal.mk (Set.range (fun a => allCrossRatios (fam a))) = 𝔠 := by
  apply continuum_range_of_finite_fibres _ hα
  intro b
  by_cases hb : b ∈ Set.range (fun a => allCrossRatios (fam a))
  · obtain ⟨a,rfl⟩ := hb
    apply Set.Finite.of_injOn (f:=g) _ hg.injOn (crossRatios_finite (fam a))
    intro x hx
    have h : allCrossRatios (fam x) = allCrossRatios (fam a) := hx
    rw [←h]
    exact hm x
  · apply Set.Finite.subset Set.finite_empty
    intro a ha
    exact False.elim (hb ⟨a,ha⟩)

theorem frequencyFamily_continuum {n : ℕ} (hn : 5≤n) :
    Cardinal.mk (Set.range (fun t : Set.Ioo (-1:ℝ) 1 => allCrossRatios (realFamily n t))) = 𝔠 := by
  let fam (t : Set.Ioo (-1:ℝ) 1) := realFamily n t
  let g (t : Set.Ioo (-1:ℝ) 1) := C n 1 1*C n 1 2 + t.val*S n 1 1*S n 1 2
  apply continuum_crossRatio_image fam g (Cardinal.mk_Ioo_real (by norm_num))
  · intro t t' h
    apply Subtype.ext
    apply family_crossRatio_injective hn t.val (Real.sqrt (1-t.val^2)) t'.val (Real.sqrt (1-t'.val^2))
    rw [family_crossRatio hn, family_crossRatio hn]
    exact h
  · intro t
    refine ⟨(⟨1,by omega⟩,⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩),?_⟩
    exact family_crossRatio hn _ _

theorem fourFamily_continuum :
    Cardinal.mk (Set.range (fun t : Set.Ioo (-1:ℝ) 1 => allCrossRatios (realFourFamily t))) = 𝔠 := by
  let fam (t : Set.Ioo (-1:ℝ) 1) := realFourFamily t
  let g (t : Set.Ioo (-1:ℝ) 1) : ℝ := t.val
  apply continuum_crossRatio_image fam g (Cardinal.mk_Ioo_real (by norm_num))
  · exact Subtype.val_injective
  · intro t
    refine ⟨(1,0,2,0),?_⟩
    exact fourFamily_crossRatio _ _

theorem row_gram_of_column_gram {n : ℕ} (hn : n≠0) (H : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (h : H.conjTranspose * H = Matrix.diagonal (fun _ => (n:ℍ[ℝ]))) :
    H * H.conjTranspose = Matrix.diagonal (fun _ => (n:ℍ[ℝ])) := by
  have hnR : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hdiag : Matrix.diagonal (fun _ : Fin n => (n:ℍ[ℝ])) =
      (n:ℝ) • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext k
    simp only [Pi.smul_apply]
    rw [← Quaternion.coe_mul_eq_smul, mul_one, Quaternion.coe_natCast]
  have hleft : (n:ℝ)⁻¹ • H.conjTranspose * H = 1 := by
    rw [Matrix.smul_mul, h, hdiag, smul_smul, inv_mul_cancel₀ hnR, one_smul]
  have hright := mul_eq_one_comm.mp hleft
  rw [Matrix.mul_smul] at hright
  calc
    _ = (n:ℝ) • ((n:ℝ)⁻¹ • (H * H.conjTranspose)) := by
      rw [smul_smul, mul_inv_cancel₀ hnR, one_smul]
    _ = _ := by rw [hright,hdiag]

/-- Every order ≥4 admits continuum many distinguishable dephased, genuinely
noncommuting quaternionic Hadamard matrices under the paper's exact monomial equivalence. -/
theorem allOrder_continuum (n:ℕ) (hn:4≤n) :
    ∃ fam : Set.Ioo (-1:ℝ) 1 → Matrix (Fin n) (Fin n) ℍ[ℝ],
      (∀ t, (fam t).conjTranspose * fam t = Matrix.diagonal (fun _ => (n:ℍ[ℝ])) ∧
        fam t * (fam t).conjTranspose = Matrix.diagonal (fun _ => (n:ℍ[ℝ])) ∧
        (∀ m k, normSq (fam t m k)=1) ∧
        (∀ m k, fam t ⟨0,by omega⟩ k = 1 ∧ fam t m ⟨0,by omega⟩=1) ∧
        (∃ r s k l, fam t r k * fam t s l ≠ fam t s l * fam t r k)) ∧
      Cardinal.mk (Set.range (fun t => allCrossRatios (fam t))) = 𝔠 := by
  by_cases h4 : n=4
  · subst n
    refine ⟨fun t => realFourFamily t, ?_, fourFamily_continuum⟩
    intro t
    obtain ⟨hg,hu,hd,hc⟩ := realFourFamily_qhm t t.property
    exact ⟨hg,row_gram_of_column_gram (by omega) _ hg,hu,hd,⟨2,1,1,2,hc⟩⟩
  · have h5 : 5≤n := by omega
    refine ⟨fun t => realFamily n t, ?_, frequencyFamily_continuum h5⟩
    intro t
    obtain ⟨hg,hu,hd,hc⟩ := realFamily_qhm h5 t t.property
    exact ⟨hg,row_gram_of_column_gram (by omega) _ hg,hu,hd,⟨⟨1,by omega⟩,⟨1,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,hc⟩⟩

end D5.S3.Quantum.AURICOmega.QuaternionicHadamards.FrequencyAxes
