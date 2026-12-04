/- GID: D5/S3/Analytic/MomentMinors/ThreeBandProbePositivity
   generality: G
   mirror-B: D5/B/S3/Analytic/MomentMinors/ThreeBandProbePositivity
   mirror-E: none(waiver:three-band-probe-positivity)
   anchors: []
   utility: none
   digest: Sharp Gram bounds for finite probes of three-band autocorrelations. -/
import Mathlib.Analysis.Matrix.PosDef
import D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Finite positivity of three-band autocorrelation probes -/

namespace D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity

noncomputable section

open scoped BigOperators

open D5.S3.Weil.ZetaGamma.ShiftFiberPoincareInequality

private theorem adjacent_le_path_cos (n : ℕ) (a : Fin n → ℝ) :
    (∑ i : Fin n, if h : i.val + 1 < n then a i * a ⟨i.val + 1, h⟩ else 0) ≤
      Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ i, (a i) ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := finite_complex_path_gap (n + 1) (by omega) (fun i => (a i : ℂ))
    let left : Fin (n + 2) → ℝ := fun i =>
      if hi : i.val < n + 1 then a ⟨i.val, hi⟩ else 0
    let right : Fin (n + 2) → ℝ := fun i =>
      if hi : 0 < i.val then a ⟨i.val - 1, by omega⟩ else 0
    have hterms (i : Fin (n + 2)) :
        ((if hi : i.val < n + 1 then (a ⟨i.val, hi⟩ : ℂ) else 0) -
          (if hi : 0 < i.val then (a ⟨i.val - 1, by omega⟩ : ℂ) else 0)) =
            ((left i - right i : ℝ) : ℂ) := by
      dsimp only [left, right]
      split_ifs <;> simp [Complex.ofReal_sub]
    have hreal : 4 * Real.sin (Real.pi / (2 * ((n + 1 : ℕ) + 1 : ℝ))) ^ 2 *
        (∑ i, a i ^ 2) ≤ ∑ i : Fin (n + 2), (left i - right i) ^ 2 := by
      simp_rw [hterms, Complex.normSq_ofReal] at h
      simpa only [pow_two] using h
    have hl : (∑ i : Fin (n + 2), left i ^ 2) = ∑ i, a i ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : left (Fin.last (n + 1)) = 0 := by
        simp only [left, Fin.val_last, dite_eq_right (lt_irrefl _)]
      rw [hlast, zero_pow (by decide : 2 ≠ 0), add_zero]
      apply Finset.sum_congr rfl
      intro i _
      unfold left
      rw [dite_eq_left (by exact i.isLt : (i.castSucc : ℕ) < n + 1)]
      rfl
    have hr : (∑ i : Fin (n + 2), right i ^ 2) = ∑ i, a i ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp [right]
    have hcross : (∑ i : Fin (n + 2), left i * right i) =
         ∑ i : Fin (n + 1), if h : i.val + 1 < n + 1 then a i * a ⟨i.val + 1, h⟩ else 0 := by
      rw [Fin.sum_univ_succ]
      have hzero : right 0 = 0 := by simp [right]
      rw [hzero, mul_zero, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      simp only [left, right, Fin.val_succ, Nat.zero_lt_succ, dite_eq_left, Nat.add_sub_cancel]
      split_ifs <;> simp_all [mul_comm]
    have hsquare (i : Fin (n + 2)) :
        (left i - right i)^2 = left i ^ 2 - 2 * (left i * right i) + right i ^ 2 := by ring
    simp_rw [hsquare] at hreal
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hl, hr, hcross] at hreal
    have htrig : 4 * Real.sin (Real.pi / (2 * ((n + 1 : ℕ) + 1 : ℝ))) ^ 2 =
        2 - 2 * Real.cos (Real.pi / ((n + 1 : ℕ) + 1 : ℝ)) := by
      rw [show Real.pi / ((n + 1 : ℕ) + 1 : ℝ) =
          2 * (Real.pi / (2 * ((n + 1 : ℕ) + 1 : ℝ))) by field_simp]
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * ((n + 1 : ℕ) + 1 : ℝ)))]
    rw [htrig] at hreal
    nlinarith

open scoped BigOperators

private theorem sparse_adjacent_le_sorted (s : Finset ℤ) (a : ℤ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hzero : ∀ j ∉ s, a j = 0) :
    let e := s.orderIsoOfFin rfl
    (∑ j ∈ s, a j * a (j + 1)) ≤
      ∑ i : Fin s.card,
        if h : i.val + 1 < s.card then a (e i) * a (e ⟨i.val + 1, h⟩) else 0 := by
  dsimp only
  let e := s.orderIsoOfFin rfl
  have horder : StrictMono (fun i : Fin s.card => (e i : ℤ)) := e.strictMono
  rw [← Finset.sum_attach s]
  change (∑ x : ↥s, a x * a (x + 1)) ≤ _
  rw [← e.toEquiv.sum_comp]
  apply Finset.sum_le_sum
  intro i _
  change a (e i) * a ((e i : ℤ) + 1) ≤
    if h : i.val + 1 < s.card then a (e i) * a (e ⟨i.val + 1, h⟩) else 0
  by_cases hmem : (e i : ℤ) + 1 ∈ s
  · let j := e.symm ⟨(e i : ℤ) + 1, hmem⟩
    have hj : (e j : ℤ) = (e i : ℤ) + 1 :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have hij : i < j := horder.lt_iff_lt.mp (by rw [hj]; omega)
    have hnext : i.val + 1 < s.card := by
      have hi : i.val < j.val := hij
      have hjlt := j.isLt
      omega
    let k : Fin s.card := ⟨i.val + 1, hnext⟩
    have hkj : k = j := by
      by_contra hne
      have hlt : k < j := by
        have hi : i.val < j.val := hij
        have hval : (k : ℕ) ≠ j.val := fun h => hne (Fin.ext h)
        change (k : ℕ) < j.val
        dsimp [k] at hval ⊢
        omega
      have hbetween := horder hlt
      have hik : i < k := by change i.val < i.val + 1; omega
      have hbefore := horder hik
      change (e k : ℤ) < (e j : ℤ) at hbetween
      change (e i : ℤ) < (e k : ℤ) at hbefore
      omega
    rw [dite_eq_left hnext]
    change a (e i) * a ((e i : ℤ) + 1) ≤ a (e i) * a (e k)
    rw [hkj, hj]
  · rw [hzero _ hmem, mul_zero]
    split_ifs with h
    · exact mul_nonneg (ha _) (ha _)
    · exact le_rfl

private theorem shift_sum_finite_fiber_support {n : ℕ} {L w b : ℝ}
    (hL : 0 < L) (hw : w < L) (u : ℝ → ℂ)
    (hsupp : ∀ y ∉ Set.Icc b (b + w), u y = 0)
    (t : Fin n → ℝ) (c : Fin n → ℂ) (x : ℝ) :
    ∃ s : Finset ℤ, s.card ≤ n ∧
      ∀ j ∉ s, (∑ i, c i * u (x + t i + (j : ℝ) * L)) = 0 := by
  classical
  let active (i : Fin n) := ∃ j : ℤ, u (x + t i + (j : ℝ) * L) ≠ 0
  let site (i : Fin n) : ℤ := if h : active i then Classical.choose h else 0
  let s : Finset ℤ := Finset.univ.image site
  refine ⟨s, Finset.card_image_le.trans (by simp), ?_⟩
  intro j hj
  apply Finset.sum_eq_zero
  intro i _
  suffices u (x + t i + (j : ℝ) * L) = 0 by simp [this]
  by_contra h
  have hi : active i := ⟨j, h⟩
  have hsite : u (x + t i + (site i : ℝ) * L) ≠ 0 := by
    simpa only [site, dite_eq_left hi] using Classical.choose_spec hi
  have hjmem : x + t i + (j : ℝ) * L ∈ Set.Icc b (b + w) := by
    by_contra hn
    exact h (hsupp _ hn)
  have hsmem : x + t i + (site i : ℝ) * L ∈ Set.Icc b (b + w) := by
    by_contra hn
    exact hsite (hsupp _ hn)
  have hsame : j = site i := by
    rcases lt_trichotomy j (site i) with hjlt | hEq | hgt
    · have hr : (j : ℝ) + 1 ≤ (site i : ℝ) := by
        exact_mod_cast (show j + 1 ≤ site i by omega)
      nlinarith [mul_le_mul_of_nonneg_right hr hL.le, hjmem.1, hsmem.2]
    · exact hEq
    · have hr : (site i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (show site i + 1 ≤ j by omega)
      nlinarith [mul_le_mul_of_nonneg_right hr hL.le, hjmem.2, hsmem.1]
  exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hsame.symm⟩)

private theorem sparse_adjacent_gap {n : ℕ} (s : Finset ℤ) (hs : s.card ≤ n)
    (a : ℤ → ℝ) (ha : ∀ j, 0 ≤ a j) (hzero : ∀ j ∉ s, a j = 0) :
    (∑ j ∈ s, a j * a (j + 1)) ≤
      Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ j ∈ s, (a j)^2 := by
  let e := s.orderIsoOfFin rfl
  have hcomp := sparse_adjacent_le_sorted s a ha hzero
  have hgap := adjacent_le_path_cos s.card (fun i => a (e i))
  have hmass : (∑ i : Fin s.card, a (e i) ^ 2) = ∑ j ∈ s, (a j)^2 := by
    rw [← Finset.sum_attach s]
    change _ = ∑ j : ↥s, (a j)^2
    exact e.toEquiv.sum_comp (fun j : ↥s => (a j)^2)
  rw [hmass] at hgap
  refine hcomp.trans (hgap.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · have hd : (1 : ℝ) ≤ s.card + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith [Real.pi_pos])
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hs)

open scoped ComplexConjugate

private theorem sparse_shift_pairing {n : ℕ} (s : Finset ℤ) (hs : s.card ≤ n)
    (z : ℤ → ℂ) (hz : ∀ j ∉ s, z j = 0) (phase : ℂ) (hphase : ‖phase‖ = 1) :
    |∑ j ∈ s, (phase * conj (z j) * z (j + 1)).re| ≤
      Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ j ∈ s, ‖z j‖ ^ 2 := by
  calc
    _ ≤ ∑ j ∈ s, |(phase * conj (z j) * z (j + 1)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, ‖z j‖ * ‖z (j + 1)‖ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [norm_mul, hphase, Complex.norm_conj, one_mul] using
        (Complex.abs_re_le_norm (phase * conj (z j) * z (j + 1)))
    _ ≤ _ := sparse_adjacent_gap s hs (fun j => ‖z j‖)
      (fun _ => norm_nonneg _) (fun j hj => by simp [hz _ hj])

open MeasureTheory Set
open scoped BigOperators

private theorem integral_eq_finite_period_sum (L : ℝ) (hL : 0 < L) (s : Finset ℤ)
    (g : ℝ → ℝ) (hg : Integrable g)
    (hzero : ∀ j ∉ s, ∀ x ∈ Set.Ioc 0 L, g (x + (j : ℝ) * L) = 0) :
    (∫ x, g x) = ∫ x in Set.Ioc 0 L, ∑ j ∈ s, g (x + (j : ℝ) * L) := by
  let e : ℤ ≃ AddSubgroup.zmultiples L :=
    Equiv.ofBijective (Set.codRestrict (fun j : ℤ => j • L)
      (AddSubgroup.zmultiples L) (fun j => ⟨j, rfl⟩))
      (Equiv.ofInjective (fun j : ℤ => j • L) (zsmul_left_strictMono hL).injective).bijective
  have h := (isAddFundamentalDomain_Ioc hL (0 : ℝ) volume).integral_eq_tsum'' g hg
  rw [← e.tsum_eq] at h
  have h' : (∫ x, g x) = ∑' j : ℤ, ∫ x in Set.Ioc 0 L, g (x + (j : ℝ) * L) := by
    simp only [zero_add] at h
    change (∫ x, g x) = ∑' j : ℤ, ∫ x in Set.Ioc 0 L, g (j • L + x) at h
    simpa only [zsmul_eq_mul, add_comm] using h
  rw [h', tsum_eq_sum (s := s)]
  · rw [integral_finsetSum]
    intro j _
    have hpres := measurePreserving_add_right volume ((j : ℝ) * L)
    exact (hpres.integrable_comp_of_integrable hg).integrableOn
  · intro j hj
    rw [setIntegral_congr_fun measurableSet_Ioc (hzero j hj)]
    simp

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

private def correlation (u : ℝ → ℂ) (s : ℝ) :=
  ∫ x, conj (u x) * u (x + s)

private def probeSum {n : ℕ} (u : ℝ → ℂ) (t : Fin n → ℝ) (c : Fin n → ℂ) (x : ℝ) :=
  ∑ i, c i * u (x + t i)

private theorem memLp_translate {u : ℝ → ℂ} (hu : MemLp u 2 volume) (s : ℝ) :
    MemLp (fun x => u (x + s)) 2 volume :=
  hu.comp_measurePreserving (measurePreserving_add_right volume s)

private theorem integrable_probe_pair {f g : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    Integrable (fun x => conj (f x) * g x) := by
  exact hf.star.integrable_mul hg

private theorem memLp_probeSum {n : ℕ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (t : Fin n → ℝ) (c : Fin n → ℂ) : MemLp (probeSum u t c) 2 volume := by
  unfold probeSum
  exact memLp_finsetSum _ fun i _ => (memLp_translate hu (t i)).const_mul (c i)

private theorem correlation_shift (u : ℝ → ℂ) (s t : ℝ) :
    (∫ x, conj (u (x + s)) * u (x + t)) = correlation u (t - s) := by
  have h := integral_add_right_eq_self (μ := volume) (fun x : ℝ => conj (u x) * u (x + (t - s))) s
  simpa only [correlation, show ∀ x : ℝ, x + s + (t - s) = x + t by intro; ring] using h

private theorem probeSum_shift_correlation {n : ℕ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (t : Fin n → ℝ) (c : Fin n → ℂ) (s : ℝ) :
    (∫ x, conj (probeSum u t c x) * probeSum u t c (x + s)) =
      ∑ i, ∑ j, (conj (c i) * c j) * correlation u (t j - t i + s) := by
  have hinteg (i j : Fin n) : Integrable (fun x : ℝ =>
      (conj (c i) * c j) * (conj (u (x + t i)) * u (x + (s + t j)))) :=
    (integrable_probe_pair (memLp_translate hu (t i))
      (memLp_translate hu (s + t j))).const_mul _
  calc
    _ = ∫ x : ℝ, ∑ i, ∑ j,
        (conj (c i) * c j) * (conj (u (x + t i)) * u (x + (s + t j))) := by
      congr 1
      ext x
      simp only [probeSum, map_sum, map_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_assoc]
      ring
    _ = ∑ i, ∑ j, ∫ x : ℝ,
        (conj (c i) * c j) * (conj (u (x + t i)) * u (x + (s + t j))) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hinteg i j)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => hinteg i j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, correlation_shift, show s + t j - t i = t j - t i + s by ring]

private theorem probeSum_bounded_support {n : ℕ} {w b : ℝ} (u : ℝ → ℂ)
    (hsupp : ∀ y ∉ Set.Icc b (b + w), u y = 0)
    (t : Fin n → ℝ) (c : Fin n → ℂ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < |x| → probeSum u t c x = 0 := by
  let R := |b| + |b + w| + ∑ i, |t i|
  refine ⟨R, by dsimp [R]; positivity, ?_⟩
  intro x hx
  unfold probeSum
  apply Finset.sum_eq_zero
  intro i _
  suffices u (x + t i) = 0 by simp [this]
  apply hsupp
  intro hmem
  have habs : |x + t i| ≤ |b| + |b + w| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le b, abs_nonneg (b+w), hmem.1]
    · linarith [le_abs_self (b+w), abs_nonneg b, hmem.2]
  have ht : |t i| ≤ ∑ j, |t j| := Finset.single_le_sum
    (f := fun j => |t j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hx' := abs_sub (x + t i) (t i)
  have hcancel : x + t i - t i = x := by ring
  rw [hcancel] at hx'
  dsimp [R] at hx
  linarith

private theorem probeShift_integral_abs {n : ℕ} {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (u : ℝ → ℂ) (hu : MemLp u 2 volume) (hsupp : ∀ y ∉ Set.Icc b (b + w), u y = 0)
    (t : Fin n → ℝ) (c : Fin n → ℂ) (phase : ℂ) (hphase : ‖phase‖ = 1) :
    |∫ x : ℝ, (phase * conj (probeSum u t c x) * probeSum u t c (x + L)).re| ≤
      Real.cos (Real.pi / (n + 1 : ℝ)) * ∫ x : ℝ, ‖probeSum u t c x‖ ^ 2 := by
  classical
  let F := probeSum u t c
  obtain ⟨R, hR, hF⟩ := probeSum_bounded_support u hsupp t c
  obtain ⟨M, hM⟩ := exists_nat_gt ((R + L) / L)
  have hML : R + L < (M : ℝ) * L := (div_lt_iff₀ hL).mp hM
  let J : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hFJ (j : ℤ) (hj : j ∉ J) (x : ℝ) (hx : x ∈ Set.Ioc 0 L) :
      F (x + (j : ℝ) * L) = 0 := by
    have hdist : (M : ℝ) ≤ |(j : ℝ)| := by
      simp only [J, Finset.mem_Icc, not_and_or, not_le] at hj
      rcases hj with hj | hj
      · have h : (j : ℝ) < -(M : ℝ) := by exact_mod_cast hj
        linarith [neg_le_abs (j : ℝ)]
      · have h : (M : ℝ) < (j : ℝ) := by exact_mod_cast hj
        linarith [le_abs_self (j : ℝ)]
    apply hF
    have htriangle := abs_sub (x + (j : ℝ) * L) x
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hL, abs_of_pos hx.1] at htriangle
    linarith [mul_le_mul_of_nonneg_right hdist hL.le, hx.2]
  let gMass : ℝ → ℝ := fun x => ‖F x‖ ^ 2
  let gPair : ℝ → ℝ := fun x => (phase * conj (F x) * F (x + L)).re
  have hLp : MemLp F 2 volume := memLp_probeSum hu t c
  have hMass : Integrable gMass := by
    have h := hLp.integrable_norm_rpow (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num)
    simpa [gMass, Real.rpow_two] using h
  have hPair : Integrable gPair := by
    have h := (integrable_probe_pair hLp (memLp_translate hLp L)).const_mul phase
    simpa only [gPair, mul_assoc, RCLike.re_to_complex] using h.re
  have hMassJ := integral_eq_finite_period_sum L hL J gMass hMass
    (fun j hj x hx => by simp [gMass, hFJ j hj x hx])
  have hPairJ := integral_eq_finite_period_sum L hL J gPair hPair
    (fun j hj x hx => by simp [gPair, hFJ j hj x hx])
  change |∫ x, gPair x| ≤ Real.cos (Real.pi / (n + 1 : ℝ)) * ∫ x, gMass x
  rw [hMassJ, hPairJ, ← integral_const_mul]
  have hIMass := integrable_finsetSum J (fun j _ =>
    (measurePreserving_add_right volume ((j : ℝ) * L)).integrable_comp_of_integrable hMass)
  have hIPair := integrable_finsetSum J (fun j _ =>
    (measurePreserving_add_right volume ((j : ℝ) * L)).integrable_comp_of_integrable hPair)
  have hNorm := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc 0 L))
    (fun x => ∑ j ∈ J, gPair (x + (j : ℝ) * L))
  rw [Real.norm_eq_abs] at hNorm
  refine hNorm.trans ?_
  apply setIntegral_mono_on hIPair.norm.integrableOn
    (hIMass.const_mul _).integrableOn measurableSet_Ioc
  intro x hx
  let z := fun j : ℤ => F (x + (j : ℝ) * L)
  obtain ⟨s, hs, hsz⟩ := shift_sum_finite_fiber_support hL hw u hsupp t c x
  have hsz' (j : ℤ) (hj : j ∉ s) : z j = 0 := by
    simpa only [z, F, probeSum, add_right_comm x] using hsz j hj
  let S := s.filter fun j => z j ≠ 0
  have hsubset : S ⊆ J := by
    intro j hj
    have hz := (Finset.mem_filter.mp hj).2
    by_contra hnot
    exact hz (hFJ j hnot x hx)
  have hzS (j : ℤ) (hj : j ∉ S) : z j = 0 := by
    by_contra hn
    exact hj (Finset.mem_filter.mpr ⟨by
      by_contra hnot
      exact hn (hsz' j hnot), hn⟩)
  have hzJ (j : ℤ) (hj : j ∉ S) : F (x + (j : ℝ) * L) = 0 := hzS j hj
  have hScard : S.card ≤ n := (Finset.card_filter_le _ _).trans hs
  have hSparse := sparse_shift_pairing S hScard z hzS phase hphase
  have hEqPair : (∑ j ∈ S, (phase * conj (z j) * z (j+1)).re) =
      ∑ j ∈ J, gPair (x + (j : ℝ) * L) := by
    rw [← Finset.sum_subset hsubset (fun j _ hj => by simp [gPair, hzJ j hj])]
    apply Finset.sum_congr rfl
    intro j _
    simp only [z, gPair, Int.cast_add, Int.cast_one]
    rw [show x + (↑j + 1) * L = x + ↑j * L + L by ring]
  have hEqMass : (∑ j ∈ S, ‖z j‖ ^ 2) = ∑ j ∈ J, gMass (x + (j : ℝ) * L) := by
    rw [← Finset.sum_subset hsubset (fun j _ hj => by simp [gMass, hzJ j hj])]
  rw [hEqPair, hEqMass] at hSparse
  simpa only [Real.norm_eq_abs, Function.comp_apply] using hSparse

/-- The squared integral norm of the profile generator. -/
def normalization (u : ℝ → ℂ) : ℝ := ∫ x, ‖u x‖ ^ 2

/-- The normalized three-band autocorrelation at a tuple of real probes. -/
def bandGram {n : ℕ} (u : ℝ → ℂ) (L r : ℝ) (phase : ℂ) (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    (correlation u (t j - t i) + (r : ℂ) * phase * correlation u (t j - t i - L) +
      (r : ℂ) * conj phase * correlation u (t j - t i + L)) / (normalization u : ℂ)

open Matrix

/-- The Hermitian quadratic form of the probe matrix at a coefficient vector. -/
def readout {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) : ℂ :=
  star c ⬝ᵥ (A *ᵥ c)

private theorem correlation_neg (u : ℝ → ℂ) (s : ℝ) :
    correlation u (-s) = conj (correlation u s) := by
  have h := correlation_shift u s 0
  rw [zero_sub] at h
  rw [← h]
  simp only [correlation, ← integral_conj, map_mul, starRingEnd_self_apply, add_zero]
  congr 1
  ext x
  ring

private theorem correlation_zero (u : ℝ → ℂ) :
    correlation u 0 = (normalization u : ℂ) := by
  unfold correlation normalization
  rw [← integral_complex_ofReal]
  congr 1
  ext x
  apply Complex.ext <;> simp only [add_zero, Complex.sq_norm, Complex.normSq_apply,
    Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

private theorem bandGram_hermitian {n : ℕ} (u : ℝ → ℂ) (L r : ℝ)
    (phase : ℂ) (t : Fin n → ℝ) : (bandGram u L r phase t).IsHermitian := by
  ext i j
  change conj (bandGram u L r phase t j i) = bandGram u L r phase t i j
  simp only [bandGram, Matrix.of_apply, div_eq_mul_inv, map_inv₀, map_add, map_mul,
    Complex.conj_ofReal,
    starRingEnd_self_apply, ← correlation_neg]
  rw [show -(t i - t j) = t j - t i by ring,
    show -(t i - t j - L) = t j - t i + L by ring,
    show -(t i - t j + L) = t j - t i - L by ring]
  ring

private theorem readout_bandGram {n : ℕ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (L r : ℝ) (phase : ℂ) (t : Fin n → ℝ) (c : Fin n → ℂ) :
    readout (bandGram u L r phase t) c =
      (correlation (probeSum u t c) 0 +
        (r : ℂ) * phase * correlation (probeSum u t c) (-L) +
        (r : ℂ) * conj phase * correlation (probeSum u t c) L) / (normalization u : ℂ) := by
  have hA (s : ℝ) :
      correlation (probeSum u t c) s =
        ∑ i, ∑ j, (conj (c i) * c j) * correlation u (t j - t i + s) :=
    probeSum_shift_correlation hu t c s
  simp only [readout, dotProduct, mulVec, Pi.star_apply, Complex.star_def, bandGram,
    Matrix.of_apply, hA, add_zero, sub_eq_add_neg]
  simp_rw [Finset.mul_sum, add_div, Finset.sum_div]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem bandGram_readout_eq_real {n : ℕ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (L r : ℝ) (phase : ℂ) (t : Fin n → ℝ) (c : Fin n → ℂ) :
    let F := probeSum u t c
    readout (bandGram u L r phase t) c =
      (((normalization F + 2 * r * ∫ x : ℝ, (conj phase * conj (F x) * F (x + L)).re) /
        normalization u : ℝ) : ℂ) := by
  dsimp only
  let F := probeSum u t c
  let Z := correlation F L
  have hF : MemLp F 2 volume := memLp_probeSum hu t c
  have hint : Integrable (fun x : ℝ => conj phase * (conj (F x) * F (x + L))) :=
    (integrable_probe_pair hF (memLp_translate hF L)).const_mul _
  have hRe : (∫ x : ℝ, (conj phase * conj (F x) * F (x + L)).re) =
    (conj phase * Z).re := by
    have hh := integral_re hint
    simpa only [mul_assoc, RCLike.re_to_complex, integral_const_mul, Z, correlation] using hh
  rw [readout_bandGram hu, correlation_zero, correlation_neg]
  change (((normalization F : ℂ) + (r : ℂ) * phase * conj Z +
    (r : ℂ) * conj phase * Z) / (normalization u : ℂ)) = _
  rw [hRe]
  push_cast
  congr 1
  apply Complex.ext <;> norm_num [F, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

private theorem bandGram_relative_quadratic {n : ℕ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b r : ℝ} (hL : 0 < L) (hw : w < L) (hr : 0 ≤ r)
    (hsupp : ∀ y ∉ Set.Icc b (b + w), u y = 0)
    (phase : ℂ) (hphase : ‖phase‖ = 1) (t : Fin n → ℝ) (c : Fin n → ℂ) :
    let α := 2 * r * Real.cos (Real.pi / (n + 1 : ℝ))
    (1 - α) * (readout (bandGram u L 0 phase t) c).re ≤
      (readout (bandGram u L r phase t) c).re ∧
      (readout (bandGram u L r phase t) c).re ≤
      (1 + α) * (readout (bandGram u L 0 phase t) c).re := by
  dsimp only
  rw [bandGram_readout_eq_real hu, bandGram_readout_eq_real hu]
  simp only [Complex.ofReal_re, mul_zero, zero_mul, add_zero]
  have hb := probeShift_integral_abs hL hw u hu hsupp t c (conj phase)
    (by simpa only [Complex.norm_conj] using hphase)
  have hb' := abs_le.mp hb
  constructor
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hU.le
    have hProd := mul_le_mul_of_nonneg_left hb'.1 (show 0 ≤ 2 * r by positivity)
    unfold normalization at *
    nlinarith only [hProd]
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hU.le
    have hProd := mul_le_mul_of_nonneg_left hb'.2 (show 0 ≤ 2 * r by positivity)
    unfold normalization at *
    nlinarith only [hProd]

private theorem correlation_ae_eq {u v : ℝ → ℂ} (h : u =ᵐ[volume] v) (s : ℝ) :
    correlation u s = correlation v s := by
  unfold correlation
  apply integral_congr_ae
  have hs := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h, hs] with x hx hxs
  change u (x + s) = v (x + s) at hxs
  rw [hx, hxs]

private theorem normalization_ae_eq {u v : ℝ → ℂ} (h : u =ᵐ[volume] v) :
    normalization u = normalization v :=
  Complex.ofReal_injective (by
    rw [← correlation_zero, ← correlation_zero, correlation_ae_eq h])

private theorem bandGram_ae_eq {u v : ℝ → ℂ} (h : u =ᵐ[volume] v) {n : ℕ}
    (L r : ℝ) (phase : ℂ) (t : Fin n → ℝ) :
    bandGram u L r phase t = bandGram v L r phase t := by
  unfold bandGram
  simp only [correlation_ae_eq h, normalization_ae_eq h]

private theorem bandGram_quadratic_essential_support {n : ℕ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b r : ℝ} (hL : 0 < L) (hw : w < L) (hr : 0 ≤ r)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0)
    (phase : ℂ) (hphase : ‖phase‖ = 1) (t : Fin n → ℝ) (c : Fin n → ℂ) :
    let α := 2 * r * Real.cos (Real.pi / (n + 1 : ℝ))
    (1 - α) * (readout (bandGram u L 0 phase t) c).re ≤
      (readout (bandGram u L r phase t) c).re ∧
      (readout (bandGram u L r phase t) c).re ≤
      (1 + α) * (readout (bandGram u L 0 phase t) c).re := by
  classical
  let v := (Set.Icc b (b + w)).indicator u
  have hAE : u =ᵐ[volume] v := by
    filter_upwards [hsupp] with x hx
    by_cases h : x ∈ Set.Icc b (b + w)
    · simp [v, h]
    · simp [v, h, hx h]
  have hv : MemLp v 2 volume := hu.indicator measurableSet_Icc.nullMeasurableSet
  have hv0 (y : ℝ) (hy : y ∉ Set.Icc b (b + w)) : v y = 0 := by simp [v, hy]
  rw [bandGram_ae_eq hAE, bandGram_ae_eq hAE]
  exact bandGram_relative_quadratic hv ((normalization_ae_eq hAE) ▸ hU) hL hw hr hv0
    phase hphase t c

private theorem correlation_eq_zero_of_width {u : ℝ → ℂ} {w b s : ℝ}
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0)
    (hs : w < |s|) : correlation u s = 0 := by
  have hs' := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae hsupp
  unfold correlation
  rw [← integral_zero ℝ ℂ]
  apply integral_congr_ae
  filter_upwards [hsupp, hs'] with x hx hx'
  by_cases h : x ∈ Set.Icc b (b + w)
  · have hnot : x + s ∉ Set.Icc b (b + w) := by
      intro hmem
      have : |s| ≤ w := abs_le.mpr ⟨by linarith [h.2, hmem.1], by linarith [h.1, hmem.2]⟩
      linarith
    have h₂ : u (x + s) = 0 := hx' hnot
    rw [h₂, mul_zero]
  · rw [hx h, map_zero, zero_mul]

private theorem bandGram_integer_lag {u : ℝ → ℂ} {w b L r : ℝ} (hL : 0 < L) (hw : w < L)
    (hU : 0 < normalization u)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (phase : ℂ) (k : ℤ) :
    (correlation u ((k : ℝ) * L) + (r : ℂ) * phase * correlation u ((k : ℝ) * L - L) +
      (r : ℂ) * conj phase * correlation u ((k : ℝ) * L + L)) / (normalization u : ℂ) =
    (if k = 0 then 1 else 0) + (if k = 1 then (r : ℂ) * phase else 0) +
      (if k = -1 then (r : ℂ) * conj phase else 0) := by
  have hN : (normalization u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.ne'
  have hcorr (j : ℤ) : correlation u ((j : ℝ) * L) =
      if j = 0 then (normalization u : ℂ) else 0 := by
    by_cases hj : j = 0
    · simp [hj, correlation_zero]
    · rw [ite_eq_right hj]
      apply correlation_eq_zero_of_width hsupp
      rw [abs_mul, abs_of_pos hL]
      have hj' : 1 ≤ |j| := by
        have hn := abs_pos.mpr hj
        omega
      have hr : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj'
      have hmul := mul_le_mul_of_nonneg_right hr hL.le
      linarith
  rw [show (k : ℝ) * L - L = ((k - 1 : ℤ) : ℝ) * L by push_cast; ring,
    show (k : ℝ) * L + L = ((k + 1 : ℤ) : ℝ) * L by push_cast; ring,
    hcorr, hcorr, hcorr]
  have hone : k - 1 = 0 ↔ k = 1 := by omega
  have hneg : k + 1 = 0 ↔ k = -1 := by omega
  simp only [hone, hneg]
  split_ifs <;> field_simp <;> ring

private theorem latticeMulVec {n : ℕ} {u : ℝ → ℂ} {w b L r : ℝ} (hL : 0 < L) (hw : w < L)
    (hU : 0 < normalization u)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (phase : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (bandGram u L r phase (fun j => (j.val : ℝ) * L) *ᵥ v) i =
      v i + (r : ℂ) * phase * (if h : i.val + 1 < n then v ⟨i.val + 1,h⟩ else 0) +
        (r : ℂ) * conj phase * (if h : 0 < i.val then v ⟨i.val-1, by omega⟩ else 0) := by
  classical
  have hEntry (j : Fin n) :
      bandGram u L r phase (fun k => (k.val : ℝ) * L) i j =
        (if j = i then 1 else 0) + (if j.val = i.val + 1 then (r : ℂ) * phase else 0) +
          (if j.val + 1 = i.val then (r : ℂ) * conj phase else 0) := by
    unfold bandGram
    dsimp only [Matrix.of_apply]
    rw [show (j.val : ℝ) * L - (i.val : ℝ) * L =
        ((j.val : ℤ) - (i.val : ℤ) : ℤ) * L by push_cast; ring,
      bandGram_integer_lag hL hw hU hsupp]
    have h₀ : (j.val : ℤ) - (i.val : ℤ) = 0 ↔ j = i := by
      constructor
      · intro h
        apply Fin.ext
        omega
      · intro h
        simp [h]
    have h₁ : (j.val : ℤ) - (i.val : ℤ) = 1 ↔ j.val = i.val + 1 := by omega
    have h₂ : (j.val : ℤ) - (i.val : ℤ) = -1 ↔ j.val + 1 = i.val := by omega
    simp only [h₀, h₁, h₂]
  simp only [Matrix.mulVec, dotProduct, hEntry, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  · congr 1
    by_cases h : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1,h⟩
      rw [dite_eq_left h, Finset.sum_eq_single j]
      · simp [j]
      · intro k _ hkj
        have hk : k.val ≠ i.val + 1 := fun he => hkj (Fin.ext he)
        simp [hk]
      · simp
    · rw [dite_eq_right h, mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      have hj : j.val ≠ i.val + 1 := by omega
      simp [hj]
  · by_cases h : 0 < i.val
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      rw [dite_eq_left h, Finset.sum_eq_single j]
      · simp [j, Nat.sub_add_cancel h]
      · intro k _ hkj
        have hk : k.val + 1 ≠ i.val := by
          intro he
          apply hkj (Fin.ext (by change k.val = i.val - 1; omega))
        simp [hk]
      · simp
    · rw [dite_eq_right h, mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      have hj : j.val + 1 ≠ i.val := by omega
      simp [hj]

private theorem latticeEigenvector {n : ℕ} (hn : 2 ≤ n) {u : ℝ → ℂ} {w b L r : ℝ}
    (hL : 0 < L) (hw : w < L) (hU : 0 < normalization u)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (phase : ℂ) (hphase : ‖phase‖ = 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧
      bandGram u L r phase (fun j => (j.val : ℝ) * L) *ᵥ v =
      ((1 + σ * (2 * r * Real.cos (Real.pi / (n + 1 : ℝ))) : ℝ) : ℂ) • v := by
  let θ := Real.pi / (n + 1 : ℝ)
  let a : Fin n → ℝ := fun j => Real.sin ((j.val + 1 : ℝ) * θ)
  let q := (σ : ℂ) * conj phase
  let v : Fin n → ℂ := fun j => q ^ j.val * (a j : ℂ)
  have hphaseSq : phase * conj phase = 1 := by
    have hnorm : Complex.normSq phase = 1 := by
      rw [← Complex.sq_norm, hphase]
      norm_num
    rw [Complex.mul_conj, hnorm, Complex.ofReal_one]
  have hσq : (σ : ℂ) * q = conj phase := by
    rcases hσ with h | h <;> simp [q, h]
  have hphaseq : phase * q = (σ : ℂ) := by
    rw [show phase * q = (σ : ℂ) * (phase * conj phase) by dsimp [q]; ring, hphaseSq, mul_one]
  refine ⟨v, ?_, ?_⟩
  · intro hv
    let i : Fin n := ⟨0, by omega⟩
    have ha0 : 0 < a i := by
      have hθ : 0 < θ := div_pos Real.pi_pos (by positivity)
      have hθπ : θ < Real.pi := by
        apply (div_lt_iff₀ (by positivity)).2
        have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      simpa [a, i] using Real.sin_pos_of_pos_of_lt_pi hθ hθπ
    have hi := congrFun hv i
    change q ^ (0 : ℕ) * (a i : ℂ) = 0 at hi
    simp only [pow_zero, one_mul, Complex.ofReal_eq_zero] at hi
    linarith
  · ext i
    rw [latticeMulVec hL hw hU hsupp]
    let left : ℝ := if h : 0 < i.val then a ⟨i.val-1, by omega⟩ else 0
    let right : ℝ := if h : i.val + 1 < n then a ⟨i.val+1,h⟩ else 0
    have hfwd :
        phase * (if h : i.val + 1 < n then v ⟨i.val + 1,h⟩ else 0) =
          (σ : ℂ) * q ^ i.val * (right : ℂ) := by
      by_cases h : i.val + 1 < n
      · rw [dite_eq_left h]
        dsimp [right, v]
        rw [dite_eq_left h, pow_succ]
        calc
          _ = (phase * q) * q ^ i.val * (a ⟨i.val + 1, h⟩ : ℂ) := by ring
          _ = _ := by rw [hphaseq]
      · simp [right, h]
    have hbwd :
        conj phase * (if h : 0 < i.val then v ⟨i.val-1, by omega⟩ else 0) =
          (σ : ℂ) * q ^ i.val * (left : ℂ) := by
      by_cases h : 0 < i.val
      · rw [dite_eq_left h]
        dsimp [left, v]
        rw [dite_eq_left h]
        have hpow : q ^ i.val = q ^ (i.val - 1) * q := by
          conv_lhs => rw [← Nat.sub_add_cancel h, pow_succ]
        rw [hpow]
        calc
          _ = ((σ : ℂ) * q) * q ^ (i.val - 1) * (a ⟨i.val - 1, by omega⟩ : ℂ) := by rw [hσq]; ring
          _ = _ := by ring
      · simp [left, h]
    have ha : left + right = 2 * Real.cos θ * a i := by
      have h := D5.S3.QuantumBounds.ReferenceFrameTax.sine_reference_eigenvector n i
      change (left + right) / 2 = Real.cos θ * a i at h
      linarith
    have hac : (left : ℂ) + (right : ℂ) = 2 * (Real.cos θ : ℂ) * (a i : ℂ) := by
      exact_mod_cast ha
    rw [mul_assoc _ phase, hfwd, mul_assoc _ (conj phase), hbwd]
    change q ^ i.val * (a i : ℂ) + (r : ℂ) * ((σ : ℂ) * q ^ i.val * (right : ℂ)) +
      (r : ℂ) * ((σ : ℂ) * q ^ i.val * (left : ℂ)) =
      ((1 + σ * (2 * r * Real.cos θ) : ℝ) : ℂ) * (q ^ i.val * (a i : ℂ))
    push_cast
    rw [← Complex.ofReal_cos]
    linear_combination ((r : ℂ) * (σ : ℂ) * q ^ i.val) * hac

open scoped ComplexOrder

private theorem readout_star_self {n : ℕ} (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    Complex.sq_norm]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj]

private theorem readout_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    readout (A - B) v = readout A v - readout B v := by
  simp [readout, Matrix.sub_mulVec, dotProduct_sub]

private theorem readout_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (v : Fin n → ℂ) :
    readout (z • A) v = z * readout A v := by
  simp [readout, Matrix.smul_mulVec, dotProduct_smul]

private theorem bandGram_lattice_zero_one {n : ℕ} {u : ℝ → ℂ} {w b L : ℝ}
    (hL : 0 < L) (hw : w < L) (hU : 0 < normalization u)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (phase : ℂ) :
    (bandGram (n := n) u L 0 phase (fun j => (j.val : ℝ) * L)) = 1 := by
  ext i j
  unfold bandGram
  dsimp only [Matrix.of_apply]
  rw [show (j.val : ℝ) * L - (i.val : ℝ) * L =
      ((j.val : ℤ) - (i.val : ℤ) : ℤ) * L by push_cast; ring,
    bandGram_integer_lag hL hw hU hsupp]
  classical
  simp only [Complex.ofReal_zero, zero_mul, ite_self, add_zero, sub_eq_zero, Int.natCast_inj]
  rw [Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · have hv : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
    simp [h, hv]

private theorem readout_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} {v : Fin n → ℂ}
    (hv : A *ᵥ v = lam • v) : readout A v = lam * (star v ⬝ᵥ v) := by
  simp [readout, hv, dotProduct_smul]

/-- Sharp relative bounds hold at every real probe tuple.
Both endpoints are attained on the period lattice. -/
theorem relative_gram_sharp {n : ℕ} (hn : 2 ≤ n) {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b r : ℝ} (hL : 0 < L) (hw : w < L) (hr : 0 ≤ r)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0)
    (phase : ℂ) (hphase : ‖phase‖ = 1) :
    let γ := Real.cos (Real.pi / (n + 1 : ℝ))
    let A := fun t : Fin n → ℝ => bandGram u L r phase t
    let A0 := fun t : Fin n → ℝ => bandGram u L 0 phase t
    let lattice := fun j : Fin n => (j.val : ℝ) * L
    (∀ t, (A t - ((1 - 2 * r * γ : ℝ) : ℂ) • A0 t).PosSemidef ∧
      ((((1 + 2 * r * γ : ℝ) : ℂ) • A0 t) - A t).PosSemidef) ∧
    (∃ v : Fin n → ℂ, v ≠ 0 ∧
      readout (A lattice) v = ((1 - 2 * r * γ : ℝ) : ℂ) * readout (A0 lattice) v) ∧
    (∃ v : Fin n → ℂ, v ≠ 0 ∧
      readout (A lattice) v = ((1 + 2 * r * γ : ℝ) : ℂ) * readout (A0 lattice) v) ∧
    ((∀ t, (A t).PosSemidef) ↔ r ≤ 1 / (2 * γ)) := by
  dsimp only
  let γ := Real.cos (Real.pi / (n + 1 : ℝ))
  let A := fun t : Fin n → ℝ => bandGram u L r phase t
  let A0 := fun t : Fin n → ℝ => bandGram u L 0 phase t
  let lattice := fun j : Fin n => (j.val : ℝ) * L
  have hγ : 0 < γ := by
    apply Real.cos_pos_of_mem_Ioo
    have h := div_pos Real.pi_pos (show 0 < (n : ℝ) + 1 by positivity)
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    apply (div_lt_iff₀ (by positivity)).2
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have herm (t : Fin n → ℝ) : (A t).IsHermitian := bandGram_hermitian ..
  have herm0 (t : Fin n → ℝ) : (A0 t).IsHermitian := bandGram_hermitian ..
  have herm_c (s : ℝ) (t : Fin n → ℝ) : ((s : ℂ) • A0 t).IsHermitian := by
    change ((s : ℂ) • A0 t)ᴴ = (s : ℂ) • A0 t
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (herm0 t).eq]
  have readA (s : ℝ) (t : Fin n → ℝ) (v : Fin n → ℂ) :
      ∃ x : ℝ, readout (bandGram u L s phase t) v = (x : ℂ) :=
    ⟨_, bandGram_readout_eq_real hu L s phase t v⟩
  have hquad (t : Fin n → ℝ) (v : Fin n → ℂ) :=
    bandGram_quadratic_essential_support hu hU hL hw hr hsupp phase hphase t v
  have hUpperLower (t : Fin n → ℝ) :
      (A t - ((1 - 2 * r * γ : ℝ) : ℂ) • A0 t).PosSemidef ∧
      ((((1 + 2 * r * γ : ℝ) : ℂ) • A0 t) - A t).PosSemidef := by
    constructor
    · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((herm t).sub (herm_c _ t))
      intro v
      change 0 ≤ readout _ v
      rcases readA r t v with ⟨x, hx⟩
      rcases readA 0 t v with ⟨x0, hx0⟩
      have hh := (hquad t v).1
      change (1 - 2 * r * γ) * (readout (A0 t) v).re ≤ (readout (A t) v).re at hh
      change readout (A t) v = (x : ℂ) at hx
      change readout (A0 t) v = (x0 : ℂ) at hx0
      rw [hx, hx0, Complex.ofReal_re, Complex.ofReal_re] at hh
      rw [readout_sub, readout_smul, hx, hx0, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact_mod_cast sub_nonneg.mpr hh
    · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((herm_c _ t).sub (herm t))
      intro v
      change 0 ≤ readout _ v
      rcases readA r t v with ⟨x, hx⟩
      rcases readA 0 t v with ⟨x0, hx0⟩
      have hh := (hquad t v).2
      change (readout (A t) v).re ≤ (1 + 2 * r * γ) * (readout (A0 t) v).re at hh
      change readout (A t) v = (x : ℂ) at hx
      change readout (A0 t) v = (x0 : ℂ) at hx0
      rw [hx, hx0, Complex.ofReal_re, Complex.ofReal_re] at hh
      rw [readout_sub, readout_smul, hx, hx0, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact_mod_cast sub_nonneg.mpr hh
  have hlattice : A0 lattice = 1 := bandGram_lattice_zero_one hL hw hU hsupp phase
  have hLowerEigen := latticeEigenvector hn hL hw hU hsupp phase hphase (-1) (Or.inr rfl) (r := r)
  have hUpperEigen := latticeEigenvector hn hL hw hU hsupp phase hphase 1 (Or.inl rfl) (r := r)
  rcases hLowerEigen with ⟨v, hv, hvE⟩
  rcases hUpperEigen with ⟨q, hq, hqE⟩
  have hvEq : readout (A lattice) v = ((1 - 2 * r * γ : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using readout_eigen hvE
  have hqEq : readout (A lattice) q = ((1 + 2 * r * γ : ℝ) : ℂ) * (star q ⬝ᵥ q) := by
    simpa only [one_mul] using readout_eigen hqE
  have read0 (x : Fin n → ℂ) : readout (A0 lattice) x = star x ⬝ᵥ x := by
    rw [hlattice]
    simp [readout]
  refine ⟨hUpperLower, ⟨v, hv, ?_⟩, ⟨q, hq, ?_⟩, ?_⟩
  · change readout (A lattice) v = ((1 - 2 * r * γ : ℝ) : ℂ) * readout (A0 lattice) v
    rwa [read0]
  · change readout (A lattice) q = ((1 + 2 * r * γ : ℝ) : ℂ) * readout (A0 lattice) q
    rwa [read0]
  change (∀ t, (A t).PosSemidef) ↔ r ≤ 1 / (2 * γ)
  constructor
  · intro h
    have h0 : 0 ≤ readout (A lattice) v := (h lattice).dotProduct_mulVec_nonneg _
    rw [hvEq, readout_star_self, ← Complex.ofReal_mul] at h0
    have h0' : (0 : ℝ) ≤ (1 - 2 * r * γ) * (∑ i, ‖v i‖ ^ 2) := by exact_mod_cast h0
    have hS : 0 < ∑ i, ‖v i‖ ^ 2 := by
      have hh := dotProduct_star_self_pos_iff.mpr hv
      rw [readout_star_self] at hh
      exact_mod_cast hh
    have h1 : 0 ≤ 1 - 2 * r * γ := nonneg_of_mul_nonneg_left h0' hS
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  · intro h t
    have h1 : 0 ≤ 1 - 2 * r * γ := by
      have h' := (le_div_iff₀ (by positivity : 0 < 2 * γ)).mp h
      nlinarith
    have hBase : (A0 t).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm0 t)
      intro v
      change 0 ≤ readout (A0 t) v
      rw [bandGram_readout_eq_real hu]
      simp only [mul_zero, zero_mul, add_zero]
      exact_mod_cast div_nonneg (integral_nonneg fun x => sq_nonneg _) hU.le
    have hBaseScaled : (((1 - 2 * r * γ : ℝ) : ℂ) • A0 t).PosSemidef :=
      hBase.smul (by exact_mod_cast h1)
    simpa only [sub_add_cancel] using ((hUpperLower t).1.add hBaseScaled)

end

end D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
