/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rotation covariance of a real two-level readout with a finite spectator. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (retainMatrix nextMatrix)

abbrev Frame (ι : Type*) := Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ

def localLift {ι : Type*} [DecidableEq ι] (O : Matrix (Fin 2) (Fin 2) ℝ) :
    Frame ι := O ⊗ₖ (1 : Matrix ι ι ℝ)

theorem localLift_transpose {ι : Type*} [DecidableEq ι]
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    (localLift (ι := ι) O)ᵀ = localLift Oᵀ := by
  unfold localLift
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

private theorem localLift_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    localLift (ι := ι) O * (localLift O)ᵀ = 1 := by
  rw [localLift_transpose]
  unfold localLift
  rw [← Matrix.mul_kronecker_mul, hO, Matrix.mul_one, Matrix.one_kronecker_one]

noncomputable def contract {ι : Type*} [Fintype ι] (A : Frame ι) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun b d => ∑ w, A (b, w) (d, w)

private theorem contract_mul_localLift {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Frame ι)
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract (A * localLift O) = contract A * O := by
  classical
  ext b d
  simp only [contract, localLift, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem contract_localLift_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Frame ι)
    (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract (localLift O * A) = O * contract A := by
  classical
  ext b d
  simp only [contract, localLift, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- A first-site congruence commutes with tracing out the other sites. -/
private theorem contract_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Frame ι) (O : Matrix (Fin 2) (Fin 2) ℝ) :
    contract (localLift O * A * (localLift O)ᵀ) = O * contract A * Oᵀ := by
  rw [localLift_transpose, contract_mul_localLift, contract_localLift_mul]

private theorem retain_eq_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} {a : ℝ} (hA : ∀ i, A i i = a) :
    retainMatrix c A = c • A + ((1 - c) * a) • 1 := by
  have hD : diagonal A.diag = a • (1 : Frame ι) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.one_apply, hA, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  rw [retainMatrix, hD, smul_smul]

private theorem retain_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1)
    {a : ℝ} (hA : ∀ i, A i i = a)
    (hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)) :
    retainMatrix c (localLift O * A * (localLift O)ᵀ) =
      localLift O * retainMatrix c A * (localLift O)ᵀ := by
  rw [retain_eq_of_diag c hrot, retain_eq_of_diag c hA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    localLift_mul_transpose O hO]

/-- On the flat product-statistics fiber, the normalized-square update is equivariant
under first-site orthogonal changes, for every real retention parameter. -/
private theorem nextFrame_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1)
    {a : ℝ} (hA : ∀ i, A i i = a)
    (hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)) :
    nextMatrix c (localLift O * A * (localLift O)ᵀ) =
      localLift O * nextMatrix c A * (localLift O)ᵀ := by
  let L : Frame ι := localLift O
  let R := retainMatrix c A
  have hL : Lᵀ * L = 1 := mul_eq_one_comm.mp (localLift_mul_transpose O hO)
  have hsquare : (L * R * Lᵀ) * (L * R * Lᵀ) = L * (R * R) * Lᵀ := by
    calc
      _ = L * (R * ((Lᵀ * L) * R)) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hL, Matrix.one_mul]
  have htrace : (L * (R * R) * Lᵀ).trace = (R * R).trace := by
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  unfold nextMatrix
  rw [retain_local_conj c O hO hA hrot]
  change ((L * R * Lᵀ) * (L * R * Lᵀ)).trace⁻¹ • ((L * R * Lᵀ) * (L * R * Lᵀ)) =
    L * ((R * R).trace⁻¹ • (R * R)) * Lᵀ
  rw [hsquare, htrace, Matrix.mul_smul, Matrix.smul_mul]

/-- The updated one-rebit reduced matrix conjugates by the original two-dimensional matrix. -/
theorem contract_nextFrame_local_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1)
    {a : ℝ} (hA : ∀ i, A i i = a)
    (hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)) :
    contract (nextMatrix c (localLift O * A * (localLift O)ᵀ)) =
      O * contract (nextMatrix c A) * Oᵀ := by
  rw [nextFrame_local_conj c O hO hA hrot, contract_local_conj]

def rotation (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s, -t; t, s]

theorem rotation_orthogonal (s t : ℝ) (hn : s^2+t^2=1) :
    rotation s t * (rotation s t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

def xComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 1 + M 1 0
def zComponent (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 - M 1 1

theorem rotate_x (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    xComponent (rotation s t * M * (rotation s t)ᵀ) =
      (s^2-t^2) * xComponent M + (2*s*t) * zComponent M := by
  simp [rotation, xComponent, zComponent, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  ring

theorem rotate_z (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ) :
    zComponent (rotation s t * M * (rotation s t)ᵀ) =
      (s^2-t^2) * zComponent M - (2*s*t) * xComponent M := by
  simp [rotation, xComponent, zComponent, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two]
  ring

theorem real_rotation_for_axis (x z : ℝ) (hzx : x^2+z^2=1) :
    ∃ s t : ℝ, s^2+t^2=1 ∧ 2*s*t=x ∧ s^2-t^2=z := by
  have hzmin : -1 ≤ z := by nlinarith
  by_cases h : z = -1
  · have hx0 : x = 0 := by rw [h] at hzx; nlinarith
    exact ⟨0, 1, by norm_num, by simp [hx0], by simp [h]⟩
  · have hlt : 0 < (1+z)/2 := by
      have hz' := lt_of_le_of_ne hzmin (Ne.symm h)
      linarith
    let s := Real.sqrt ((1+z)/2)
    have hs2 : s^2=(1+z)/2 := Real.sq_sqrt hlt.le
    have hs : 0<s := Real.sqrt_pos.2 hlt
    let t := x/(2*s)
    have hst : 2*s*t=x := by
      dsimp [t]
      field_simp
    have ht2 : t^2=(1-z)/2 := by
      have hd : (2*s)^2 ≠ 0 := by positivity
      show (x/(2*s))^2 = _
      rw [div_pow]
      apply (div_eq_iff hd).2
      rw [mul_pow, hs2]
      nlinarith
    exact ⟨s, t, by linarith, hst, by linarith⟩


private theorem realize_axis (x z r : ℝ) (hr : 0 < r) (h : r^2 = x^2+z^2) :
    ∃ s t : ℝ, s^2+t^2=1 ∧ 2*s*t=x/r ∧ s^2-t^2=z/r := by
  apply real_rotation_for_axis
  rw [div_pow, div_pow, ← add_div, ← h, div_self (pow_ne_zero _ hr.ne')]

/-- A real two-coordinate reading has a closed disk as its attainable set if its
state domain is rotation invariant, its vertical reading is bounded, and every
radius is already attained along the positive vertical axis. -/
theorem reaches_iff_disk {α : Type*} (domain : Set α) (x z : α → ℝ)
    (rotate : ℝ → ℝ → α → α) {R : ℝ} (hR : 0 ≤ R)
    (rotation_law : ∀ s t a, s^2+t^2=1 → a ∈ domain →
      let b := rotate s t a
      b ∈ domain ∧ x b = (s^2-t^2) * x a + (2*s*t) * z a ∧
        z b = (s^2-t^2) * z a - (2*s*t) * x a)
    (vertical_cap : ∀ a ∈ domain, |z a| ≤ R)
    (vertical_attainment : ∀ r ∈ Set.Icc 0 R,
      ∃ a ∈ domain, x a = 0 ∧ z a = r)
    (u v : ℝ) :
    (∃ a ∈ domain, x a = u ∧ z a = v) ↔ u^2+v^2 ≤ R^2 := by
  let r := Real.sqrt (u^2+v^2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=u^2+v^2 := Real.sq_sqrt (by positivity)
  constructor
  · rintro ⟨a, ha, hxa, hza⟩
    by_cases hr : r = 0
    · nlinarith [sq_nonneg R]
    have hrpos := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hsigned : r^2=(-u)^2+v^2 := by rw [neg_sq, hr2]
    obtain ⟨s,t,hn,hs,ht⟩ := realize_axis (-u) v r hrpos hsigned
    obtain ⟨hb, _, hzb⟩ := rotation_law s t a hn ha
    have hread : z (rotate s t a) = r := by
      rw [hzb, hxa, hza, hs, ht]
      field_simp
      nlinarith
    have hbound := vertical_cap (rotate s t a) hb
    rw [hread, abs_of_nonneg hr0] at hbound
    nlinarith
  · intro h
    have hrbound : r ≤ R := by nlinarith
    obtain ⟨a, ha, hxa, hza⟩ := vertical_attainment r ⟨hr0, hrbound⟩
    by_cases hr : r = 0
    · have hu0 : u=0 := by nlinarith [sq_nonneg v]
      have hv0 : v=0 := by nlinarith [sq_nonneg u]
      exact ⟨a, ha, hxa.trans hu0.symm, hza.trans (hr.trans hv0.symm)⟩
    have hrpos := lt_of_le_of_ne hr0 (Ne.symm hr)
    obtain ⟨s,t,hn,hs,ht⟩ := realize_axis u v r hrpos hr2
    obtain ⟨hb, hxb, hzb⟩ := rotation_law s t a hn ha
    refine ⟨rotate s t a, hb, ?_, ?_⟩
    · rw [hxb, hxa, hza, hs]
      field_simp
      ring
    · rw [hzb, hxa, hza, ht]
      field_simp
      ring

/-- Every radius below a nonnegative retained-energy cap is realized by a retention multiplier in `[0,1]`. -/
theorem interpolated_ratio (c d cap : ℝ) (hd : 0 < d) (hcap : 0 ≤ cap)
    (r : ℝ) (hr : r ∈ Set.Icc 0 (c^2 * cap / (d + c^2 * cap))) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (c*t)^2 * cap / (d + (c*t)^2 * cap) = r := by
  let s := c^2 * cap
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg c) hcap
  have hds : 0 < d + s := add_pos_of_pos_of_nonneg hd hs
  have hmax : r ≤ s / (d + s) := hr.2
  have hlt : r < 1 := hmax.trans_lt ((div_lt_iff₀ hds).2 (by linarith))
  have hr0 := hr.1
  by_cases hz : s = 0
  · have hrz : r = 0 := le_antisymm (by simpa [hz] using hmax) hr0
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hrz]⟩
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
    have hpos : 0 < s * (1-r) := mul_pos hs' (sub_pos.mpr hlt)
    let q := d*r/(s*(1-r))
    have hq : 0 ≤ q := div_nonneg (mul_nonneg hd.le hr0) hpos.le
    have hq1 : q ≤ 1 := by
      have h := (le_div_iff₀ hds).1 hmax
      apply (div_le_iff₀ hpos).2
      nlinarith
    let t := Real.sqrt q
    have ht : t^2 = q := Real.sq_sqrt hq
    have ht0 : 0 ≤ t := Real.sqrt_nonneg q
    have ht1 : t ≤ 1 := by nlinarith
    refine ⟨t, ⟨ht0,ht1⟩, ?_⟩
    have hst : (c*t)^2*cap = s*q := by
      rw [mul_pow, ht]
      dsimp [s]
      ring
    have hsq : s*q = d*r / (1-r) := by
      dsimp [q]
      field_simp
    rw [hst, hsq]
    have hd' : 0 < d + d*r/(1-r) := by positivity
    apply (div_eq_iff hd'.ne').2
    field_simp
    ring

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
