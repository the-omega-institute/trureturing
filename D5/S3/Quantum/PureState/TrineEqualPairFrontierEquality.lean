/- GID: D5/S3/Quantum/PureState/TrineEqualPairFrontierEquality
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/TrineEqualPairFrontierEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complex Gram rigidity and the exact ranks along the equal-pair trine frontier. -/

import D5.S3.Quantum.PureState.TrineEqualPairFrontier
import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.TrineEqualPairFrontier

open Matrix TrineHeraldedCloning TrinePairedSuccess
open scoped ComplexOrder

noncomputable section

local notation "Gram" => Matrix (Fin 3) (Fin 3) ℂ

local notation "Fits" => fun (ω : ℂ) (σ : Fin 3 ≃ Fin 3) (p q : ℝ) (S : Gram) =>
  PosSemidef S ∧ PosSemidef (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) ∧
    S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)

local notation "Feasible" => fun (ω : ℂ) (σ : Fin 3 ≃ Fin 3) (p : ℝ) =>
  Set.ofPred (fun q : ℝ => ∃ S, Fits ω σ p q S)

private theorem upper_radius (p q : ℝ) (hq : 2 / 3 ≤ q) :
    let b := min q (6 - 8 * q)
    Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) =
      Real.sqrt (p * (6 - 7 * q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - q)) := by
  dsimp only
  rw [min_eq_right (by linarith : 6 - 8 * q ≤ q),
    show q + (6 - 8 * q) = 6 - 7 * q by ring,
    show (1 - p) * (10 - 8 * q + (6 - 8 * q)) = 16 * ((1 - p) * (1 - q)) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

private theorem junction_radius (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    let c := Real.sqrt (p * (6 - 7 * (2 / 3)) / 2) +
      8 * Real.sqrt ((1 - p) * (1 - 2 / 3))
    (2 ≤ c ↔ p ≤ 338 / 363) ∧ (c = 2 ↔ p = 338 / 363) := by
  let s := Real.sqrt (2 * p / 3)
  let t := Real.sqrt ((1 - p) / 3)
  have hs : s ^ 2 = 2 * p / 3 := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 = (1 - p) / 3 := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hc : 0 < 33 * (s + 2 / 3) := by positivity
  have hf : (2 - s) ^ 2 - (8 * t) ^ 2 = (s - 26 / 33) * (33 * (s + 2 / 3)) := by
    nlinarith only [hs, ht]
  have hsrad : s ≤ 26 / 33 ↔ p ≤ 338 / 363 := by
    rw [← sq_le_sq₀ hs₀ (by norm_num : (0 : ℝ) ≤ 26 / 33), hs]
    constructor <;> intro h <;> linarith
  have hsq := sq_le_sq₀ (by linarith : 0 ≤ 2 - s) (by linarith : 0 ≤ 8 * t)
  have hle : 2 ≤ s + 8 * t ↔ p ≤ 338 / 363 := by
    rw [← hsrad]
    constructor
    · intro h
      have h' := hsq.mpr (by linarith only [h])
      have hm : (s - 26 / 33) * (33 * (s + 2 / 3)) ≤ 0 := by linarith only [hf, h']
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hm hc)
    · intro h
      have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hc.le
      have h' := hsq.mp (by linarith only [hf, hm])
      linarith only [h']
  have heq : s + 8 * t = 2 ↔ p = 338 / 363 := by
    constructor
    · intro h
      have hm : (s - 26 / 33) * (33 * (s + 2 / 3)) = 0 := by nlinarith only [hf, h]
      have he := (mul_eq_zero.mp hm).resolve_right hc.ne'
      nlinarith only [sub_eq_zero.mp he, hs]
    · intro h
      have he : s = 26 / 33 := by
        apply (sq_eq_sq₀ hs₀ (by norm_num)).mp
        rw [hs, h]
        norm_num
      have ht' : t = 5 / 33 := by
        apply (sq_eq_sq₀ ht₀ (by norm_num)).mp
        rw [ht, h]
        norm_num
      rw [he, ht']
      norm_num
  dsimp only
  rw [show p * (6 - 7 * (2 / 3)) / 2 = 2 * p / 3 by ring,
    show (1 - p) * (1 - 2 / 3) = (1 - p) / 3 by ring]
  exact ⟨hle, heq⟩

private theorem score_eq_of_greatest {ω : ℂ} (hw : IsPrimitiveRoot ω 3)
    {σ : Fin 3 ≃ Fin 3} {p q : ℝ} (hQ : IsGreatest (Feasible ω σ p) q)
    (hq : q < 6 / 7) :
    let b := min q (6 - 8 * q)
    Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) = 2 := by
  let score : ℝ → ℝ := fun r =>
    let b := min r (6 - 8 * r)
    Real.sqrt (p * (r + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * r + b))
  change score q = 2
  obtain ⟨hp, hp₁, hq₀, _, hscore⟩ := (equal_pair_success_feasible_iff ω hw σ p q).mp hQ.1
  refine le_antisymm (le_of_not_gt ?_) hscore
  intro h
  have hcont : Continuous score := by dsimp [score]; fun_prop
  have hopen : IsOpen {r : ℝ | 2 < score r} := isOpen_lt continuous_const hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen q h
  let r := q + min (ε / 2) ((6 / 7 - q) / 2)
  have hqr : q < r := by dsimp [r]; exact lt_add_of_pos_right _ (lt_min (by positivity) (by linarith))
  have hdist : r - q < ε := by
    have := min_le_left (ε / 2) ((6 / 7 - q) / 2)
    dsimp [r]
    linarith
  have hr : r ≤ 6 / 7 := by
    have := min_le_right (ε / 2) ((6 / 7 - q) / 2)
    dsimp [r]
    linarith
  have hs : 2 < score r :=
    hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqr.le)] using hdist)
  exact hqr.not_ge (hQ.2 ((equal_pair_success_feasible_iff ω hw σ p r).mpr
    ⟨hp, hp₁, hq₀.trans hqr.le, hr, hs.le⟩))

private theorem greatest_ranges {ω : ℂ} (hw : IsPrimitiveRoot ω 3)
    {σ : Fin 3 ≃ Fin 3} {p q : ℝ} (hQ : IsGreatest (Feasible ω σ p) q) :
    (q = 6 / 7 ↔ p ≤ 9 / 16) ∧
    (2 / 3 < q ↔ p < 338 / 363) ∧ (q = 2 / 3 ↔ p = 338 / 363) := by
  have hfront := equal_pair_success_maximum_iff ω hw σ p
  have hp := hfront.1.mp ⟨q, hQ.1⟩
  have hp₁ : p < 1 := by linarith [hp.2]
  obtain ⟨Q, hgreat, hbranches⟩ := hfront.2 hp
  have he : Q = q := le_antisymm (hQ.2 hgreat.1) (hgreat.2 hQ.1)
  subst Q
  obtain ⟨_, _, _, hqmax, hs⟩ := (equal_pair_success_feasible_iff ω hw σ p q).mp hQ.1
  dsimp only at hs
  let upper : ℝ → ℝ := fun r =>
    Real.sqrt (p * (6 - 7 * r) / 2) + 8 * Real.sqrt ((1 - p) * (1 - r))
  have hanti : StrictAntiOn upper (Set.Icc (2 / 3) (6 / 7)) := by
    intro x hx y hy hxy
    dsimp [upper]
    apply add_lt_add_of_le_of_lt
    · exact Real.sqrt_le_sqrt (by gcongr)
    · exact mul_lt_mul_of_pos_left
        (Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith [hy.2])) (by gcongr))
        (by norm_num)
  have hJ := junction_radius p hp.1 hp₁.le
  by_cases hplateau : p ≤ 9 / 16
  · have hq : q = 6 / 7 := by simpa [hplateau] using hbranches
    rw [hq]
    norm_num [hplateau, show p < 338 / 363 by linarith, show p ≠ 338 / 363 by linarith]
  have hqstrict : q < 6 / 7 := by
    apply lt_of_le_of_ne hqmax
    intro h
    subst q
    rw [upper_radius p (6 / 7) (by norm_num)] at hs
    rw [show (6 : ℝ) - 7 * (6 / 7) = 0 by norm_num] at hs
    have hr : 1 / 4 ≤ Real.sqrt ((1 - p) * (1 - 6 / 7)) := by
      simp at hs
      linarith only [hs]
    have := (Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 4)).mp hr
    exact hplateau (by linarith)
  have hscore := score_eq_of_greatest hw hQ hqstrict
  dsimp only at hscore
  have hj : (2 / 3 : ℝ) ∈ Set.Icc (2 / 3) (6 / 7) := ⟨le_rfl, by norm_num⟩
  refine ⟨by simp [hqstrict.ne, hplateau], ?_, ?_⟩
  · constructor
    · intro h
      have hl := hanti hj ⟨h.le, hqmax⟩ h
      rw [upper_radius p q h.le] at hscore
      change upper q = 2 at hscore
      rw [hscore] at hl
      exact lt_of_le_of_ne (hJ.1.mp hl.le) (fun he => hl.ne' (hJ.2.mpr he))
    · intro h
      have hm : q ∈ Set.Icc (2 / 3) (6 / 7) := by
        simp only [ite_eq_right hplateau, ite_eq_left h.le] at hbranches
        exact hbranches.1
      exact lt_of_le_of_ne hm.1 (fun he => by
        rw [← he, upper_radius p (2 / 3) le_rfl] at hscore
        exact h.ne (hJ.2.mp hscore))
  · constructor
    · intro he
      rw [he, upper_radius p (2 / 3) le_rfl] at hscore
      exact hJ.2.mp hscore
    · intro he
      have hm : q ∈ Set.Icc (2 / 3) (6 / 7) := by
        simp only [ite_eq_right hplateau, ite_eq_left he.le] at hbranches
        exact hbranches.1
      rw [upper_radius p q hm.1] at hscore
      exact (hanti.injOn hm hj (hscore.trans (hJ.2.mpr he).symm))

private theorem odd_form {A : Gram} (hA : A.PosSemidef)
    {d : ℝ} (h₁ : A 1 1 = ↑d) (h₂ : A 2 2 = ↑d) :
    (star (![0, 1, -1] : Fin 3 → ℂ) ⬝ᵥ (A *ᵥ ![0, 1, -1])) =
      ↑(2 * (d - (A 1 2).re) : ℝ) := by
  have h₃ := hA.isHermitian.apply 1 2
  norm_num [dotProduct, mulVec, Fin.sum_univ_succ, Pi.star_apply, h₁, h₂]
  rw [← h₃]
  apply Complex.ext
  · simp
    ring
  · simp

private theorem odd_bound {A : Gram} (hA : A.PosSemidef)
    {d : ℝ} (h₁ : A 1 1 = ↑d) (h₂ : A 2 2 = ↑d) : (A 1 2).re ≤ d := by
  have h := hA.dotProduct_mulVec_nonneg (![0, 1, -1] : Fin 3 → ℂ)
  rw [odd_form hA h₁ h₂, Complex.zero_le_real] at h
  linarith

private theorem odd_entries {A : Gram} (hA : A.PosSemidef)
    {d : ℝ} (h₁ : A 1 1 = ↑d) (h₂ : A 2 2 = ↑d) (he : (A 1 2).re = d) :
    A 1 2 = ↑d ∧ A 0 1 = A 0 2 := by
  have hn := hA.dotProduct_mulVec_zero_iff.mp (by rw [odd_form hA h₁ h₂, he]; simp)
  have hc (i : Fin 3) : A i 1 = A i 2 := by
    apply sub_eq_zero.mp
    simpa [mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg] using congrFun hn i
  exact ⟨(hc 1).symm.trans h₁, hc 0⟩

private theorem even_bound {A : Gram} (hA : A.PosSemidef)
    {a d : ℝ} (h₀ : A 0 0 = ↑a) (h₁ : A 1 1 = ↑d) (h₂ : A 2 2 = ↑d) :
    ‖(A 0 1 + A 0 2) / 2‖ ^ 2 ≤ a * (d + (A 1 2).re) / 2 := by
  let E : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1 / 2; 0, 1 / 2]
  have hdet := (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same E).det_nonneg).1
  have h₁₂ := hA.isHermitian.apply 2 1
  have h₀₁ := hA.isHermitian.apply 1 0
  have h₀₂ := hA.isHermitian.apply 2 0
  rw [Matrix.det_fin_two] at hdet
  norm_num [E, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, h₀, h₁, h₂,
    ← h₁₂, ← h₀₁, ← h₀₂, Complex.star_def, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hdet
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]
  nlinarith only [hdet]

private theorem curved_entries {X M : Gram} {p q : ℝ}
    (hp : 0 ≤ p) (hp₁ : p < 1) (hX : X.PosSemidef) (hM : M.PosSemidef)
    (h₀ : X 0 0 = ↑p) (h₁ : X 1 1 = ↑q) (h₂ : X 2 2 = ↑q)
    (hres : ∀ i j, M i j = if i = j then 8 - 8 * X i i else 2 + X i j)
    (hs : let b := min q (6 - 8 * q)
      Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) = 2) :
    let b := min q (6 - 8 * q)
    X 1 2 = ↑b ∧ X 0 1 = X 0 2 ∧ X 0 1 = ↑(-Real.sqrt (p * (q + b) / 2)) := by
  let b := min q (6 - 8 * q)
  let z := (X 1 2).re
  let u := (X 0 1 + X 0 2) / 2
  let A := fun r : ℝ => Real.sqrt (p * (q + r) / 2)
  let B := fun r : ℝ => 2 * Real.sqrt ((1 - p) * (10 - 8 * q + r))
  change A b + B b = 2 at hs
  have hMd (i : Fin 3) (t : ℝ) (ht : X i i = ↑t) : M i i = ↑(8 - 8 * t : ℝ) := by
    simp [hres, ht]
  have hMo (i j : Fin 3) (hij : i ≠ j) : M i j = 2 + X i j := by simp [hres, hij]
  have hm := hMd 0 p h₀
  have hm₁ := hMd 1 q h₁
  have hm₂ := hMd 2 q h₂
  have hz₁ := odd_bound hX h₁ h₂
  have hz₂ := odd_bound hM hm₁ hm₂
  rw [hMo 1 2 (by decide)] at hz₂
  norm_num at hz₂
  have hzb : z ≤ b := le_min hz₁ (by dsimp [z]; linarith)
  have hu : ‖u‖ ^ 2 ≤ p * (q + z) / 2 := even_bound hX h₀ h₁ h₂
  have hv := even_bound hM hm hm₁ hm₂
  rw [hMo 0 1 (by decide), hMo 0 2 (by decide), hMo 1 2 (by decide)] at hv
  have hv' : ‖2 + u‖ ^ 2 ≤ 4 * ((1 - p) * (10 - 8 * q + z)) := by
    rw [show (2 + X 0 1 + (2 + X 0 2)) / 2 = 2 + u by dsimp [u]; ring] at hv
    norm_num at hv
    dsimp [z]
    nlinarith only [hv]
  have huA : ‖u‖ ≤ A z := Real.le_sqrt_of_sq_le hu
  have hvB : ‖2 + u‖ ≤ B z := by
    have h := Real.le_sqrt_of_sq_le (show (‖2 + u‖ / 2) ^ 2 ≤
      (1 - p) * (10 - 8 * q + z) by linarith only [hv'])
    dsimp [B]
    linarith only [h]
  have hsum : 2 ≤ ‖u‖ + ‖2 + u‖ := by
    have h := norm_add_le (-u) (2 + u)
    rw [show -u + (2 + u) = 2 by ring, norm_neg] at h
    simpa using h
  have hAz : A z ≤ A b := Real.sqrt_le_sqrt (by gcongr)
  have hze : z = b := by
    by_contra hne
    have hlt := lt_of_le_of_ne hzb hne
    have hBz : B z < B b := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      exact Real.sqrt_lt_sqrt (show 0 ≤ (1 - p) * (10 - 8 * q + z) by
        linarith only [hv', sq_nonneg ‖2 + u‖])
        (mul_lt_mul_of_pos_left (by linarith only [hlt]) (sub_pos.mpr hp₁))
    linarith only [hs, hsum, huA, hvB, hAz, hBz]
  have hzentry : X 1 2 = ↑b ∧ X 0 1 = X 0 2 := by
    by_cases hb : q ≤ 6 - 8 * q
    · have he : b = q := min_eq_left hb
      rw [he] at hze ⊢
      exact odd_entries hX h₁ h₂ hze
    · have he : b = 6 - 8 * q := min_eq_right (le_of_not_ge hb)
      have hMentry := odd_entries hM hm₁ hm₂ (by
        rw [hMo 1 2 (by decide)]
        norm_num
        change 2 + z = _
        linarith only [hze, he])
      rw [hMo 1 2 (by decide), hMo 0 1 (by decide), hMo 0 2 (by decide)] at hMentry
      refine ⟨?_, add_left_cancel hMentry.2⟩
      rw [he]
      have h := hMentry.1
      push_cast at h ⊢
      linear_combination h
  rw [hze] at huA hvB
  have hure : u.re = -A b := by
    have h₁ := (abs_le.mp (Complex.abs_re_le_norm u)).1
    have h₂ := Complex.re_le_norm (2 + u)
    norm_num at h₂
    linarith only [h₁, h₂, huA, hvB, hs]
  have huim : u.im = 0 := by
    have h := (Complex.abs_re_le_norm u).antisymm (by
      rw [hure, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact huA)
    exact (Complex.abs_re_eq_norm.mp h)
  have hue : u = ↑(-A b) := Complex.ext (by simpa using hure) (by simpa using huim)
  have hu₀ : u = X 0 1 := by simp [u, ← hzentry.2]
  exact ⟨hzentry.1, hzentry.2, hu₀ ▸ hue⟩

private theorem plateau_entries {ω : ℂ} (hw : IsPrimitiveRoot ω 3)
    (σ : Fin 3 ≃ Fin 3) (p : ℝ) (S : Gram) (hS : Fits ω σ p (6 / 7) S) :
    gauge (fun i => ω ^ (σ i).val) σ S =
      !![↑p, 0, 0; 0, ↑(6 / 7 : ℝ), ↑(-(6 / 7) : ℝ);
        0, ↑(-(6 / 7) : ℝ), ↑(6 / 7 : ℝ)] := by
  obtain ⟨hS, hR, hp, hq₁, hq₂⟩ := hS
  let τ : Fin 3 ≃ Fin 3 := ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)).trans σ
  have ht₀ : τ 0 = σ 1 := rfl
  have ht₁ : τ 1 = σ 2 := rfl
  have ht₂ : τ 2 = σ 0 := rfl
  have hpair := (paired_success_optimum ω hw τ).2.1
  obtain ⟨_, _, hform, _⟩ := (hpair p S _).mp ⟨⟨hS, hR, rfl⟩, by
    change (S (τ 0) (τ 0)).re + (S (τ 1) (τ 1)).re = _
    rw [ht₀, ht₁, hq₁, hq₂]
    norm_num, by simp only [ht₂, hp, Complex.ofReal_re]⟩
  have hidx : τ.symm (σ 0) = 2 ∧ τ.symm (σ 1) = 0 ∧ τ.symm (σ 2) = 1 := by
    exact ⟨τ.symm_apply_eq.mpr ht₂.symm, τ.symm_apply_eq.mpr ht₀.symm,
      τ.symm_apply_eq.mpr ht₁.symm⟩
  let d : Fin 3 → ℂ := fun i => ω ^ (σ i).val
  let v : Fin 3 → ℂ := fun i => ![1, -1, 0] (τ.symm (σ i))
  let e : Fin 3 → ℂ := fun i => ![0, 0, 1] (τ.symm (σ i))
  have hphase (i : Fin 3) : d i * star (d i) = 1 := phase_unit ω hw _
  ext i j
  rw [hform]
  simp only [TrinePairedSuccess.gauge, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    outerGram, vecMulVec_apply, Pi.star_apply, star_mul', star_star]
  calc
    _ = (d i * star (d i)) * (d j * star (d j)) *
        ((6 / 7 : ℂ) * (v i * star (v j)) + (p : ℂ) * (e i * star (e j))) := by
      dsimp [d, v, e]
      ring
    _ = _ := by
      rw [hphase, hphase, one_mul, one_mul]
      fin_cases i <;> fin_cases j <;>
        norm_num [v, e, hidx.1, hidx.2.1, hidx.2.2, Complex.div_re, Complex.div_im]

/-- At the greatest attainable equal probability, the complex success Gram is unique.
In the reordered phase gauge both it and eight times the residual Gram have real entries. -/
theorem equal_pair_success_maximum_rigidity (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (σ : Fin 3 ≃ Fin 3) (p q : ℝ) (hQ : IsGreatest (Feasible ω σ p) q) :
    let d := fun i => ω ^ (σ i).val
    let b := min q (6 - 8 * q)
    let a := Real.sqrt (p * (q + b) / 2)
    (∃! S, Fits ω σ p q S) ∧
    ∀ S, Fits ω σ p q S →
      gauge d σ S = !![↑p, ↑(-a), ↑(-a); ↑(-a), ↑q, ↑b; ↑(-a), ↑b, ↑q] ∧
      (8 : ℂ) • gauge d σ (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) =
        !![↑(8 * (1 - p)), ↑(2 - a), ↑(2 - a);
           ↑(2 - a), ↑(8 * (1 - q)), ↑(2 + b);
           ↑(2 - a), ↑(2 + b), ↑(8 * (1 - q))] := by
  dsimp only
  let d : Fin 3 → ℂ := fun i => ω ^ (σ i).val
  let b := min q (6 - 8 * q)
  let a := Real.sqrt (p * (q + b) / 2)
  have hd (i : Fin 3) : d i * star (d i) = 1 := phase_unit ω hw _
  obtain ⟨hp, hpmax⟩ := (equal_pair_success_maximum_iff ω hw σ p).1.mp ⟨q, hQ.1⟩
  have hqmax := ((equal_pair_success_feasible_iff ω hw σ p q).mp hQ.1).2.2.2.1
  have hentries (S : Gram) (h : Fits ω σ p q S) :
      let R := gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
      gauge d σ S = !![↑p, ↑(-a), ↑(-a); ↑(-a), ↑q, ↑b; ↑(-a), ↑b, ↑q] ∧
      (8 : ℂ) • gauge d σ R =
        !![↑(8 * (1 - p)), ↑(2 - a), ↑(2 - a);
           ↑(2 - a), ↑(8 * (1 - q)), ↑(2 + b);
           ↑(2 - a), ↑(2 + b), ↑(8 * (1 - q))] := by
    dsimp only
    let X := gauge d σ S
    let M := (8 : ℂ) • gauge d σ (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1)
    have hres : ∀ i j, M i j = if i = j then 8 - 8 * X i i else 2 + X i j :=
      gauge_residual ω hw σ S
    have hX : X = !![↑p, ↑(-a), ↑(-a); ↑(-a), ↑q, ↑b; ↑(-a), ↑b, ↑q] := by
      rcases eq_or_lt_of_le hqmax with hq | hq
      · have hform := plateau_entries hw σ p S (hq ▸ h)
        have hb : b = -(6 / 7) := by dsimp [b]; rw [hq]; norm_num
        have ha : a = 0 := by simp [a, hq, hb]
        simpa only [hq, hb, ha, neg_zero, Complex.ofReal_zero] using hform
      · obtain ⟨hS, hR, hSp, hSq₁, hSq₂⟩ := h
        have hx := gauge_psd d σ hS
        have hm : M.PosSemidef := (gauge_psd d σ hR).smul (by norm_num [Complex.nonneg_iff])
        have h₀ : X 0 0 = ↑p := (gauge_diag d σ hd S 0).trans hSp
        have h₁ : X 1 1 = ↑q := (gauge_diag d σ hd S 1).trans hSq₁
        have h₂ : X 2 2 = ↑q := (gauge_diag d σ hd S 2).trans hSq₂
        obtain ⟨hb, hu, ha⟩ := curved_entries hp (by linarith) hx hm h₀ h₁ h₂ hres
          (score_eq_of_greatest hw hQ hq)
        change X 1 2 = ↑b at hb
        change X 0 1 = ↑(-a) at ha
        change X 0 1 = X 0 2 at hu
        have ha₂ := hu.symm.trans ha
        have lower (i j : Fin 3) (t : ℝ) (he : X i j = ↑t) : X j i = ↑t := by
          have hh : X j i = star (X i j) := (hx.isHermitian.apply j i).symm
          rw [hh, he]
          simp
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [h₀, h₁, h₂, hb, ha, ha₂, lower 0 1 _ ha, lower 0 2 _ ha₂,
            lower 1 2 _ hb]
    refine ⟨hX, ?_⟩
    change M = _
    ext i j
    rw [hres i j, hX]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring
  obtain ⟨S, hS⟩ := hQ.1
  exact ⟨⟨S, hS, fun T hT => gauge_injective d σ hd
    ((hentries T hT).1.trans (hentries S hS).1.symm)⟩, hentries⟩

private theorem rank_gauge (d : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3)
    (hd : ∀ i, d i * star (d i) = 1) (A : Gram) : (gauge d σ A).rank = A.rank := by
  have hform : gauge d σ A = diagonal d * A.submatrix σ σ * diagonal (star d) := by
    ext i j
    simp [TrinePairedSuccess.gauge, diagonal_mul, mul_diagonal, Pi.star_apply]
  have hdn (i : Fin 3) : d i ≠ 0 := left_ne_zero_of_mul (by rw [hd]; exact one_ne_zero)
  rw [hform, rank_mul_eq_left_of_det_ne_zero _ _
      (by simpa [det_diagonal, Pi.star_apply] using
        (Finset.prod_ne_zero_iff.mpr (fun i _ => star_ne_zero.mpr (hdn i)) :
          ∏ i : Fin 3, star (d i) ≠ 0)),
    rank_mul_eq_right_of_det_ne_zero _ _ (by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hdn i), rank_submatrix]

private theorem rank_symmetric_entries (d u q b : ℂ) (hd : d ≠ 0 ∨ u = 0) :
    (!![d, u, u; u, q, b; u, b, q] : Gram).rank =
      (if d = 0 then 0 else 1) +
      (if 2 * (q + b) - 4 * u ^ 2 / d = 0 then 0 else 1) +
      (if q - b = 0 then 0 else 1) := by
  classical
  let A : Gram := !![d, u, u; u, q, b; u, b, q]
  let P : Gram := !![1, -2 * u / d, 0; 0, 1, 1; 0, 1, -1]
  let v : Fin 3 → ℂ := ![d, 2 * (q + b) - 4 * u ^ 2 / d, 2 * (q - b)]
  have hP : P.det ≠ 0 := by norm_num [P, det_fin_three]
  have he : Pᵀ * A * P = diagonal v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, P, v, Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply] <;>
      rcases hd with hd | rfl <;> (try field_simp) <;> ring
  change A.rank = _
  rw [← rank_mul_eq_left_of_det_ne_zero _ _ hP,
    ← rank_mul_eq_right_of_det_ne_zero _ _ (by simpa using hP : Pᵀ.det ≠ 0)]
  rw [← Matrix.mul_assoc, he, rank_diagonal]
  have hc : (∑ i : Fin 3, if v i ≠ 0 then 1 else 0) =
      (Finset.univ.filter fun i => v i ≠ 0).card := by
    simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ) (fun i => v i ≠ 0) Finset.univ
  rw [Fintype.card_subtype, ← hc]
  simp [Fin.sum_univ_succ, v, mul_eq_zero, Nat.add_assoc]
  rfl

/-- The success and residual ranks on the whole upper frontier, including both
junctions and both endpoints of the designated probability. -/
theorem equal_pair_success_maximum_ranks (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (σ : Fin 3 ≃ Fin 3) (p q : ℝ) (hQ : IsGreatest (Feasible ω σ p) q)
    (S : Gram) (hS : Fits ω σ p q S) :
    let R := gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
    (S.rank, R.rank) =
      if p = 0 then (1, 2)
      else if p < 9 / 16 then (2, 2)
      else if p < 338 / 363 then (2, 1)
      else if p = 338 / 363 then (1, 1)
      else (1, 2) := by
  dsimp only
  obtain ⟨hp, hpmax⟩ := (equal_pair_success_maximum_iff ω hw σ p).1.mp ⟨q, hQ.1⟩
  by_cases hend : p = 14 / 15
  · have h := (TrineDesignatedSuccess.designated_success_eq_iff ω hw (σ 0) S).mp
      ⟨hS.1, hS.2.1, by rw [hS.2.2.1, Complex.ofReal_re, hend]⟩
    rw [h.2.2.1, h.2.2.2, hend]
    norm_num
  obtain ⟨he, hgt, hj⟩ := greatest_ranges hw hQ
  obtain ⟨_, _, hq₀, hqmax, _⟩ := (equal_pair_success_feasible_iff ω hw σ p q).mp hQ.1
  let d : Fin 3 → ℂ := fun i => ω ^ (σ i).val
  let b := min q (6 - 8 * q)
  let a := Real.sqrt (p * (q + b) / 2)
  let D := 8 * (1 - p)
  let E := 8 * (1 - q)
  have hD : D ≠ 0 := by dsimp [D]; linarith
  have hd (i : Fin 3) : d i * star (d i) = 1 := phase_unit ω hw _
  obtain ⟨hX, hM⟩ := (equal_pair_success_maximum_rigidity ω hw σ p q hQ).2 S hS
  change gauge d σ S = !![↑p, ↑(-a), ↑(-a); ↑(-a), ↑q, ↑b; ↑(-a), ↑b, ↑q] at hX
  let R := gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
  change (8 : ℂ) • gauge d σ R =
    !![↑D, ↑(2 - a), ↑(2 - a); ↑(2 - a), ↑E, ↑(2 + b); ↑(2 - a), ↑(2 + b), ↑E] at hM
  have hqa : 0 ≤ q + b := by
    dsimp [b]
    rw [add_min]
    exact le_min (by linarith) (by linarith)
  have ha : a ^ 2 = p * (q + b) / 2 := Real.sq_sqrt (by positivity)
  have hpzero : p = 0 → q = 6 / 7 := fun h => he.mpr (by rw [h]; norm_num)
  have hplateau (h : q = 6 / 7) : b = -(6 / 7) ∧ a = 0 := by
    have hb : b = -(6 / 7) := by dsimp [b]; rw [h]; norm_num
    exact ⟨hb, by simp [a, h, hb]⟩
  have hXeven : 2 * (q + b) - 4 * (-a) ^ 2 / p = 0 := by
    by_cases h : p = 0
    · have hq := hpzero h
      rw [hq, (hplateau hq).1, h]
      norm_num
    · apply (sub_eq_zero.mpr ((eq_div_iff h).mpr _))
      nlinarith only [ha]
  have hModd : E - (2 + b) = 0 ↔ 2 / 3 ≤ q := by
    dsimp [E, b]
    constructor
    · intro h
      by_contra! hn
      rw [min_eq_left (by linarith)] at h
      linarith
    · intro h
      rw [min_eq_right (by linarith)]
      ring
  have hXodd : q - b = 0 ↔ q ≤ 2 / 3 := by
    dsimp [b]
    constructor
    · intro h
      by_contra! hn
      rw [min_eq_right (by linarith)] at h
      linarith
    · intro h
      rw [min_eq_left (by linarith), sub_self]
  have hMeven : 2 * (E + (2 + b)) - 4 * (2 - a) ^ 2 / D = 0 ↔ 9 / 16 ≤ p := by
    rw [sub_eq_zero, eq_div_iff hD]
    rcases eq_or_lt_of_le hqmax with hq | hq
    · obtain ⟨hb, ha₀⟩ := hplateau hq
      have hp' := he.mp hq
      rw [hb, ha₀]
      dsimp [D, E]
      rw [hq]
      constructor <;> intro h <;> linarith
    · have hs := score_eq_of_greatest hw hQ hq
      change a + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) = 2 at hs
      have ht : 0 ≤ (1 - p) * (10 - 8 * q + b) := by
        apply mul_nonneg (by linarith)
        dsimp [b]
        rw [add_min]
        exact le_min (by linarith) (by linarith)
      have hsq := Real.sq_sqrt ht
      have hp' : 9 / 16 < p := lt_of_not_ge (fun h => hq.ne (he.mpr h))
      refine iff_of_true ?_ hp'.le
      dsimp [D, E]
      linear_combination -16 * hsq + 4 * (2 - a +
        2 * Real.sqrt ((1 - p) * (10 - 8 * q + b))) * hs
  have hrX : S.rank = (if p = 0 then 0 else 1) + (if q ≤ 2 / 3 then 0 else 1) := by
    rw [← rank_gauge d σ hd S, hX, rank_symmetric_entries]
    · norm_cast
      simp [show 2 * (q + b) - 4 * a ^ 2 / p = 0 by simpa using hXeven, hXodd]
    · by_cases h : p = 0
      · exact Or.inr (by simp [(hplateau (hpzero h)).2])
      · exact Or.inl (by exact_mod_cast h)
  have hrM : R.rank = 1 + (if 9 / 16 ≤ p then 0 else 1) + (if 2 / 3 ≤ q then 0 else 1) := by
    rw [← rank_gauge d σ hd R, ← rank_smul_of_mem_nonZeroDivisors _ (c := (8 : ℂ))
      (mem_nonZeroDivisors_of_ne_zero (by norm_num)), hM, rank_symmetric_entries
      _ _ _ _ (Or.inl (by exact_mod_cast hD))]
    norm_cast
    simp [hD, hMeven, hModd]
  change (S.rank, R.rank) = _
  rw [hrX, hrM]
  by_cases hzero : p = 0
  · have hq : q = 6 / 7 := hpzero hzero
    norm_num [hq, hzero]
  by_cases hlow : p < 9 / 16
  · have hq : q = 6 / 7 := he.mpr hlow.le
    norm_num [hq, hzero, hlow, hlow.not_ge]
  by_cases hmid : p < 338 / 363
  · have hq := hgt.mpr hmid
    simp [hzero, hlow, hmid, le_of_not_gt hlow, hq.le, hq.not_ge]
  by_cases hjunction : p = 338 / 363
  · have hq := hj.mpr hjunction
    norm_num [hq, hjunction]
  have hq : q < 2 / 3 := by
    apply lt_of_le_of_ne (le_of_not_gt (fun h => hmid (hgt.mp h)))
    exact fun h => hjunction (hj.mp h)
  simp [hzero, hlow, hmid, hjunction, le_of_not_gt hlow, hq.le, hq.not_ge]

end

end D5.S3.Quantum.PureState.TrineEqualPairFrontier
