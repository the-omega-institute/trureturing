/- GID: D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency
   generality: G
   mirror-B: D5/B/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact one-way deficiency and an attaining simulator for two point-mass null laws. -/

import D5.S3.Estimation.SequentialDecisionRisk.FiniteDeficiencyRiskTransfer
import D5.S3.TotalVariation.Metric

/-!
Two-label deficiency when the label-zero laws are point masses. The atoms
themselves witness nonemptiness of both observation spaces.
-/

noncomputable section

open scoped BigOperators ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency

open D5.S3.Divergence.ClassicalDPI
open D5.S3.Estimation.DecisionRisk.DescentDefectBounds
open D5.S3.Estimation.SequentialDecisionRisk.FiniteDeficiencyRiskTransfer
open D5.S3.TotalVariation.Metric
open D5.S3.TotalVariation.Pinsker

variable {X Y : Type*}

private def pointMass {A : Type*} (z : A) : A → ℝ :=
  deterministicPostprocess (fun _ : Unit => z) ()

@[simp] private theorem pointMass_self {A : Type*} (z : A) : pointMass z z = 1 := by
  classical
  simp [pointMass, deterministicPostprocess]

private theorem pointMass_of_ne {A : Type*} {z i : A} (hi : i ≠ z) :
    pointMass z i = 0 := by
  classical
  simp [pointMass, deterministicPostprocess, Ne.symm hi]

private theorem pointMass_nonneg {A : Type*} (z i : A) : 0 ≤ pointMass z i := by
  classical
  by_cases hi : i = z
  · subst i
    simp
  · simp [pointMass_of_ne hi]

private theorem sum_pointMass {A : Type*} [Fintype A] (z : A) :
    (∑ i, pointMass z i) = 1 := by
  classical
  simp only [pointMass, deterministicPostprocess, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem atom_mass_le_one {A : Type*} [Fintype A] (v : A → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hsum : (∑ i, v i) = 1) (z : A) : v z ≤ 1 := by
  calc
    v z ≤ ∑ i, v i := Finset.single_le_sum (fun i _ => hv i) (Finset.mem_univ z)
    _ = 1 := hsum

private theorem sum_away_from_atom {A : Type*} [Fintype A] [DecidableEq A]
    (v : A → ℝ) (hsum : (∑ i, v i) = 1) (z : A) :
    (∑ i ∈ Finset.univ.erase z, v i) = 1 - v z := by
  have h := Finset.sum_erase_add Finset.univ v (Finset.mem_univ z)
  rw [hsum] at h
  linarith only [h]

private theorem eq_pointMass_of_atom_mass_one {A : Type*} [Fintype A]
    (v : A → ℝ) (hv : ∀ i, 0 ≤ v i) (hsum : (∑ i, v i) = 1)
    (z : A) (hz : v z = 1) : v = pointMass z := by
  classical
  have hrest : (∑ i ∈ Finset.univ.erase z, v i) = 0 := by
    rw [sum_away_from_atom v hsum z, hz, sub_self]
  funext i
  by_cases hi : i = z
  · subst i
    simpa only [pointMass_self] using hz
  · rw [pointMass_of_ne hi]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp hrest i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

private theorem channelOutput_pointMass [Fintype X] (W : X → Y → ℝ) (z : X) :
    channelOutput W (pointMass z) = W z := by
  classical
  funext y
  simp only [channelOutput, pointMass, deterministicPostprocess, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_channelOutput [Fintype X] [Fintype Y] (K : FiniteMarkovKernel X Y)
    (v : X → ℝ) :
    (∑ y, channelOutput K.1 v y) = ∑ x, v x := by
  change (∑ y, ∑ x, v x * K.1 x y) = ∑ x, v x
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, K.2.2 x, mul_one]

private theorem singleton_gap_le_tv [Fintype Y] (v w : Y → ℝ)
    (hmass : (∑ y, v y) = ∑ y, w y) (z : Y) :
    |v z - w z| ≤ totalVariation v w := by
  classical
  have hgap :
      |(∑ y ∈ ({z} : Finset Y), v y) - ∑ y ∈ ({z} : Finset Y), w y| ≤
        totalVariation v w :=
    (total_variation_eq_sup_event_gap v w hmass).2 ⟨{z}, rfl⟩
  simpa only [Finset.sum_singleton] using hgap

private theorem label_error_le_uniform [Fintype X] [Fintype Y]
    (P : Fin 2 → X → ℝ) (Q : Fin 2 → Y → ℝ)
    (K : FiniteMarkovKernel X Y) (i : Fin 2) :
    totalVariation (Q i) (channelOutput K.1 (P i)) ≤ uniformSimulationError Q P K := by
  unfold uniformSimulationError
  exact Finset.le_sup' (fun j => totalVariation (Q j) (channelOutput K.1 (P j)))
    (Finset.mem_univ i)

private def atomMixture (y0 : Y) (b : ℝ) (R : Y → ℝ) : Y → ℝ :=
  fun y => b * pointMass y0 y + (1 - b) * R y

private def residual (y0 : Y) (m : ℝ) (v : Y → ℝ) : Y → ℝ :=
  fun y => (v y - m * pointMass y0 y) / (1 - m)

private theorem residual_probability [Fintype Y] (y0 : Y) (m : ℝ) (v : Y → ℝ)
    (hv : ∀ y, 0 ≤ v y) (hsum : (∑ y, v y) = 1) (hm : m ≤ v y0) (hm1 : m < 1) :
    (∀ y, 0 ≤ residual y0 m v y) ∧ (∑ y, residual y0 m v y) = 1 := by
  classical
  have hden := sub_pos.mpr hm1
  constructor
  · intro y
    unfold residual
    refine div_nonneg ?_ hden.le
    by_cases hy : y = y0
    · subst y
      simpa only [pointMass_self, mul_one, sub_nonneg] using hm
    · simpa only [pointMass_of_ne hy, mul_zero, sub_zero] using hv y
  · simp only [residual]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      sum_pointMass, mul_one, div_self hden.ne']

private theorem atomMixture_residual (y0 : Y) (m : ℝ) (v : Y → ℝ) (hm : m < 1) :
    atomMixture y0 m (residual y0 m v) = v := by
  funext y
  unfold atomMixture residual
  rw [mul_comm (1 - m), div_mul_cancel₀ _ (sub_pos.mpr hm).ne']
  ring

private theorem atomMixture_probability [Fintype Y] (y0 : Y) (b : ℝ) (R : Y → ℝ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hR : ∀ y, 0 ≤ R y) (hRsum : (∑ y, R y) = 1) :
    (∀ y, 0 ≤ atomMixture y0 b R y) ∧ (∑ y, atomMixture y0 b R y) = 1 := by
  constructor
  · intro y
    exact add_nonneg (mul_nonneg hb (pointMass_nonneg y0 y))
      (mul_nonneg (sub_nonneg.mpr hb1) (hR y))
  · simp only [atomMixture]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_pointMass, hRsum]
    ring

private theorem tv_atomMixture [Fintype Y] (y0 : Y) (R : Y → ℝ)
    (hR : ∀ y, 0 ≤ R y) (hRsum : (∑ y, R y) = 1) (hR0 : R y0 = 0) (b c : ℝ) :
    totalVariation (atomMixture y0 b R) (atomMixture y0 c R) = |b - c| := by
  classical
  have hdiff (y : Y) :
      atomMixture y0 b R y - atomMixture y0 c R y = (b - c) * (pointMass y0 y - R y) := by
    unfold atomMixture
    ring
  have habs (y : Y) : |pointMass y0 y - R y| = pointMass y0 y + R y := by
    by_cases hy : y = y0
    · subst y
      simp [hR0]
    · simp [pointMass_of_ne hy, abs_of_nonneg (hR y)]
  simp only [totalVariation, hdiff, abs_mul, habs]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_pointMass, hRsum]
  ring

private def twoRows (x0 : X) (atAtom offAtom : Y → ℝ) : X → Y → ℝ := by
  classical
  exact fun x => if x = x0 then atAtom else offAtom

private theorem twoRows_stochastic [Fintype Y] (x0 : X) (v w : Y → ℝ)
    (hv : (∀ y, 0 ≤ v y) ∧ (∑ y, v y) = 1)
    (hw : (∀ y, 0 ≤ w y) ∧ (∑ y, w y) = 1) :
    IsRowStochastic (twoRows x0 v w) := by
  classical
  constructor
  · intro x y
    by_cases hx : x = x0
    · simpa only [twoRows, ite_eq_left hx] using hv.1 y
    · simpa only [twoRows, ite_eq_right hx] using hw.1 y
  · intro x
    by_cases hx : x = x0
    · simpa only [twoRows, ite_eq_left hx] using hv.2
    · simpa only [twoRows, ite_eq_right hx] using hw.2

private theorem channelOutput_twoRows [Fintype X]
    (x0 : X) (v w : Y → ℝ) (u : X → ℝ) (hu : (∑ x, u x) = 1) :
    channelOutput (twoRows x0 v w) u =
      fun y => u x0 * v y + (1 - u x0) * w y := by
  classical
  funext y
  unfold channelOutput
  rw [← Finset.sum_erase_add Finset.univ
    (fun x => u x * twoRows x0 v w x y) (Finset.mem_univ x0)]
  have hsum :
      (∑ x ∈ Finset.univ.erase x0, u x * twoRows x0 v w x y) =
        ∑ x ∈ Finset.univ.erase x0, u x * w y := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [twoRows, ite_eq_right (Finset.mem_erase.mp hx).1]
  rw [hsum, ← Finset.sum_mul, sum_away_from_atom u hu x0]
  simp [twoRows, add_comm]

/-- Write `q` for the mass of `v` at `y0` and `δ` for the point mass at `y0`.
For `q < p`, the row at `x0` is `(1-a)δ + aR` and every other row is `R`,
where `a = (p-q)/(1+p)` and `R = (v-qδ)/(1-q)`. For `p ≤ q` and `p < 1`,
the row at `x0` is `δ` and every other row is `(v-pδ)/(1-p)`. At `p = q = 1`,
every row is `δ`. -/
def binaryPointMassSimulator (p : ℝ) (v : Y → ℝ) (x0 : X) (y0 : Y) : X → Y → ℝ :=
  let q := v y0
  if q < p then
    let a := (p - q) / (1 + p)
    let R := residual y0 q v
    twoRows x0 (atomMixture y0 (1 - a) R) R
  else if p < 1 then
    twoRows x0 (pointMass y0) (residual y0 p v)
  else
    fun _ => pointMass y0

variable [Fintype X] [Fintype Y]

private theorem binary_point_mass_lower_bound
    (P : Fin 2 → X → ℝ) (Q : Fin 2 → Y → ℝ) (x0 : X) (y0 : Y)
    (hP : IsRowStochastic P) (hQ : IsRowStochastic Q)
    (hP0 : P 0 x0 = 1) (hQ0 : Q 0 y0 = 1) (K : FiniteMarkovKernel X Y) :
    max 0 (P 1 x0 - Q 1 y0) / (1 + P 1 x0) ≤ uniformSimulationError Q P K := by
  let p := P 1 x0
  let q := Q 1 y0
  let out := fun i : Fin 2 => channelOutput K.1 (P i)
  let e := uniformSimulationError Q P K
  have hp : 0 ≤ p := hP.1 1 x0
  have hden : 0 < 1 + p := by linarith
  have hgap (i : Fin 2) : |Q i y0 - out i y0| ≤ e := by
    have hmass : (∑ y, Q i y) = ∑ y, out i y := by
      change (∑ y, Q i y) = ∑ y, channelOutput K.1 (P i) y
      rw [hQ.2 i, sum_channelOutput, hP.2 i]
    exact (singleton_gap_le_tv (Q i) (out i) hmass y0).trans
      (label_error_le_uniform P Q K i)
  have h0 : 1 - e ≤ out 0 y0 := by
    have h := (abs_le.mp (hgap 0)).2
    rw [hQ0] at h
    linarith only [h]
  have h1 : out 1 y0 ≤ q + e := by
    have h := (abs_le.mp (hgap 1)).1
    change -e ≤ q - out 1 y0 at h
    linarith only [h]
  have hout0 : out 0 = K.1 x0 := by
    change channelOutput K.1 (P 0) = K.1 x0
    rw [eq_pointMass_of_atom_mass_one (P 0) (hP.1 0) (hP.2 0) x0 hP0,
      channelOutput_pointMass]
  -- Retain only the x0 term in the nonnegative label-one output sum.
  have hdom : p * out 0 y0 ≤ out 1 y0 := by
    rw [hout0]
    change P 1 x0 * K.1 x0 y0 ≤ ∑ x, P 1 x * K.1 x y0
    exact Finset.single_le_sum (fun x _ => mul_nonneg (hP.1 1 x) (K.2.1 x y0))
      (Finset.mem_univ x0)
  have he : 0 ≤ e := (abs_nonneg _).trans (hgap 0)
  change max 0 (p - q) / (1 + p) ≤ e
  apply (div_le_iff₀ hden).2
  apply max_le
  · exact mul_nonneg he hden.le
  · have hchain : p * (1 - e) ≤ q + e :=
      (mul_le_mul_of_nonneg_left h0 hp).trans (hdom.trans h1)
    calc
      p - q = p * (1 - e) - q + p * e := by ring
      _ ≤ q + e - q + p * e := add_le_add_left (sub_le_sub_right hchain q) _
      _ = e * (1 + p) := by ring

/-- A single explicitly specified stochastic kernel attains the same error
at both labels, including the exact-garbling cases. -/
theorem exists_attaining_binary_point_mass_simulator
    (P : Fin 2 → X → ℝ) (Q : Fin 2 → Y → ℝ) (x0 : X) (y0 : Y)
    (hP : IsRowStochastic P) (hQ : IsRowStochastic Q)
    (hP0 : P 0 x0 = 1) (hQ0 : Q 0 y0 = 1) :
    ∃ K : FiniteMarkovKernel X Y,
      K.1 = binaryPointMassSimulator (P 1 x0) (Q 1) x0 y0 ∧
      (∀ i : Fin 2, totalVariation (Q i) (channelOutput K.1 (P i)) =
        max 0 (P 1 x0 - Q 1 y0) / (1 + P 1 x0)) ∧
      uniformSimulationError Q P K = max 0 (P 1 x0 - Q 1 y0) / (1 + P 1 x0) := by
  classical
  let p := P 1 x0
  let q := Q 1 y0
  let e := max 0 (p - q) / (1 + p)
  let W := binaryPointMassSimulator p (Q 1) x0 y0
  suffices h : IsRowStochastic W ∧
      ∀ i : Fin 2, totalVariation (Q i) (channelOutput W (P i)) = e by
    refine ⟨⟨W, h.1⟩, rfl, h.2, ?_⟩
    unfold uniformSimulationError
    apply Finset.sup'_eq_of_forall
    intro i _
    exact h.2 i
  have hPpoint := eq_pointMass_of_atom_mass_one (P 0) (hP.1 0) (hP.2 0) x0 hP0
  have hQpoint := eq_pointMass_of_atom_mass_one (Q 0) (hQ.1 0) (hQ.2 0) y0 hQ0
  have hδ : (∀ y, 0 ≤ pointMass y0 y) ∧ (∑ y, pointMass y0 y) = 1 :=
    ⟨pointMass_nonneg y0, sum_pointMass y0⟩
  have hp0 : 0 ≤ p := hP.1 1 x0
  have hq0 : 0 ≤ q := hQ.1 1 y0
  have hp1 : p ≤ 1 := atom_mass_le_one (P 1) (hP.1 1) (hP.2 1) x0
  have hq1 : q ≤ 1 := atom_mass_le_one (Q 1) (hQ.1 1) (hQ.2 1) y0
  have hden : 0 < 1 + p := by linarith
  by_cases hqp : q < p
  · let a := (p - q) / (1 + p)
    let R := residual y0 q (Q 1)
    have hq_lt : q < 1 := hqp.trans_le hp1
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hqp.le) hden.le
    have ha1 : a ≤ 1 := by
      change (p - q) / (1 + p) ≤ 1
      apply (div_le_iff₀ hden).2
      linarith only [hq0]
    have he : e = a := by
      simp only [e, a, max_eq_right (sub_nonneg.mpr hqp.le)]
    have hR : (∀ y, 0 ≤ R y) ∧ (∑ y, R y) = 1 :=
      residual_probability y0 q (Q 1) (hQ.1 1) (hQ.2 1) le_rfl hq_lt
    have hR0 : R y0 = 0 := by
      change (q - q * pointMass y0 y0) / (1 - q) = 0
      simp only [pointMass_self, mul_one, sub_self, zero_div]
    have hW : W = twoRows x0 (atomMixture y0 (1 - a) R) R := by
      simp only [W, binaryPointMassSimulator, ite_eq_left (show Q 1 y0 < p from hqp), a, R, q]
    have hW_stoch : IsRowStochastic W := by
      rw [hW]
      exact twoRows_stochastic x0 _ _
        (atomMixture_probability y0 _ R (sub_nonneg.mpr ha1) (by linarith only [ha0])
          hR.1 hR.2) hR
    refine ⟨hW_stoch, ?_⟩
    have hcoeff : p * (1 - a) = q + a := by
      have ha : a * (1 + p) = p - q := div_mul_cancel₀ _ hden.ne'
      calc
        p * (1 - a) = p + a - a * (1 + p) := by ring
        _ = q + a := by
          rw [ha]
          ring
    have hout0 : channelOutput W (P 0) = atomMixture y0 (1 - a) R := by
      rw [hPpoint, channelOutput_pointMass, hW]
      simp only [twoRows, ite_true]
    have hout1 : channelOutput W (P 1) = atomMixture y0 (q + a) R := by
      rw [hW, channelOutput_twoRows x0 _ _ (P 1) (hP.2 1)]
      funext y
      change p * ((1 - a) * pointMass y0 y + (1 - (1 - a)) * R y) +
        (1 - p) * R y = (q + a) * pointMass y0 y + (1 - (q + a)) * R y
      rw [← hcoeff]
      ring
    have htarget0 : Q 0 = atomMixture y0 1 R := by
      rw [hQpoint]
      funext y
      simp [atomMixture]
    have htarget1 : Q 1 = atomMixture y0 q R :=
      (atomMixture_residual y0 q (Q 1) hq_lt).symm
    intro i
    fin_cases i
    · change totalVariation (Q 0) (channelOutput W (P 0)) = e
      rw [htarget0, hout0, tv_atomMixture y0 R hR.1 hR.2 hR0, he]
      rw [show 1 - (1 - a) = a by ring, abs_of_nonneg ha0]
    · change totalVariation (Q 1) (channelOutput W (P 1)) = e
      rw [htarget1, hout1, tv_atomMixture y0 R hR.1 hR.2 hR0, he]
      rw [show q - (q + a) = -a by ring, abs_neg, abs_of_nonneg ha0]
  · have hpq : p ≤ q := le_of_not_gt hqp
    have he : e = 0 := by
      simp only [e, max_eq_left (sub_nonpos.mpr hpq), zero_div]
    have exact_error (h : ∀ i : Fin 2, channelOutput W (P i) = Q i) (i : Fin 2) :
        totalVariation (Q i) (channelOutput W (P i)) = e :=
      ((total_variation_eq_zero_iff _ _).2 (h i).symm).trans he.symm
    by_cases hp_lt : p < 1
    · let S := residual y0 p (Q 1)
      have hW : W = twoRows x0 (pointMass y0) S := by
        simp only [W, binaryPointMassSimulator, ite_eq_right (show ¬ Q 1 y0 < p from hqp),
          ite_eq_left hp_lt, S]
      have hW_stoch : IsRowStochastic W := by
        rw [hW]
        exact twoRows_stochastic x0 _ _ hδ
          (residual_probability y0 p (Q 1) (hQ.1 1) (hQ.2 1) hpq hp_lt)
      refine ⟨hW_stoch, exact_error ?_⟩
      intro i
      fin_cases i
      · change channelOutput W (P 0) = Q 0
        rw [hPpoint, hQpoint, channelOutput_pointMass, hW]
        simp only [twoRows, ite_true]
      · change channelOutput W (P 1) = Q 1
        rw [hW, channelOutput_twoRows x0 _ _ (P 1) (hP.2 1)]
        exact atomMixture_residual y0 p (Q 1) hp_lt
    · have hp_eq : p = 1 := le_antisymm hp1 (le_of_not_gt hp_lt)
      have hq_eq : q = 1 := le_antisymm hq1 (hp_eq.symm.trans_le hpq)
      have hQpoint1 := eq_pointMass_of_atom_mass_one (Q 1) (hQ.1 1) (hQ.2 1) y0 hq_eq
      have hW : W = fun _ : X => pointMass y0 := by
        simp only [W, binaryPointMassSimulator, ite_eq_right (show ¬ Q 1 y0 < p from hqp),
          ite_eq_right hp_lt]
      constructor
      · rw [hW]
        exact ⟨fun _ => hδ.1, fun _ => hδ.2⟩
      · apply exact_error
        have hout (i : Fin 2) : channelOutput W (P i) = pointMass y0 := by
          rw [hW]
          funext y
          change (∑ x, P i x * pointMass y0 y) = pointMass y0 y
          rw [← Finset.sum_mul, hP.2 i, one_mul]
        intro i
        fin_cases i
        · exact (hout 0).trans hQpoint.symm
        · exact (hout 1).trans hQpoint1.symm

/-- Exact one-way deficiency for finite two-label experiments whose label-zero
rows are deterministic at the specified atoms. -/
theorem finite_deficiency_binary_point_mass
    (P : Fin 2 → X → ℝ) (Q : Fin 2 → Y → ℝ) (x0 : X) (y0 : Y)
    (hP : IsRowStochastic P) (hQ : IsRowStochastic Q)
    (hP0 : P 0 x0 = 1) (hQ0 : Q 0 y0 = 1) :
    finiteDeficiency Q P = ENNReal.ofReal (max 0 (P 1 x0 - Q 1 y0) / (1 + P 1 x0)) := by
  obtain ⟨K, _, _, hK⟩ :=
    exists_attaining_binary_point_mass_simulator P Q x0 y0 hP hQ hP0 hQ0
  unfold finiteDeficiency
  refine le_antisymm ((iInf_le _ K).trans_eq (congrArg ENNReal.ofReal hK)) ?_
  exact le_iInf fun L => ENNReal.ofReal_le_ofReal
    (binary_point_mass_lower_bound P Q x0 y0 hP hQ hP0 hQ0 L)

end D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency
