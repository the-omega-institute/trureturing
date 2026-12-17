/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/FiniteBinomial
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Finite Binomial for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.TruncatedTaylor

open MvPowerSeries Finsupp Finset

noncomputable section

private theorem single_unit_degree (n : ℕ) : (single () n).degree = n := by
  simp [Finsupp.degree_single]

private theorem single_unit_exponent (x : Unit →₀ ℕ) : single () (x ()) = x := by
  apply Finsupp.ext
  intro u
  cases u
  simp

theorem binomial_homogeneous_eq (a : ℝ) (n : ℕ) :
    MvPowerSeries.homogeneousComponent n (binomialFormalSeries a) =
      MvPowerSeries.C (Ring.choose a n)*MvPowerSeries.X ()^n := by
  apply MvPowerSeries.ext
  intro m
  rw [← single_unit_exponent m, coeff_homogeneousComponent,single_unit_degree]
  have hC : coeff (single () (m ())) (binomialFormalSeries a) = Ring.choose a (m ()) := by
    change PowerSeries.coeff (m ()) (binomialFormalSeries a) = _
    simp [binomialFormalSeries]
  rw [hC]
  have hx : (MvPowerSeries.X () : MvPowerSeries Unit ℝ)^n = monomial (single () n) 1 := by
    change (monomial (single () 1) (1:ℝ))^n = _
    rw [monomial_pow, one_pow]
    have hIndex : n • (single () 1 : Unit →₀ ℕ) = single () n := by
      apply Finsupp.ext
      intro i
      cases i
      simp
    rw [hIndex]
  rw [hx, coeff_C_mul, coeff_monomial]
  by_cases he : m () = n
  · simp [he]
  · have he' : single () (m ()) ≠ single () n := by
      intro h
      exact he (by simpa using DFunLike.congr_fun h ())
    simp [he,he',Ne.symm he,Ne.symm he']

theorem normalized_binomial_truncation {ι : Type*} [Finite ι] (n : ℕ) (a c : ℝ)
    (p : MvPowerSeries ι ℝ) (hc : p.constantCoeff = c) :
    let q := (p-MvPowerSeries.C c)*MvPowerSeries.C c⁻¹
    (normalizedBinomial c a p).truncTotal n =
      (∑ j ∈ range n, MvPowerSeries.C (Ring.choose a j)*q^j).truncTotal n := by
  intro q
  have hq : q.constantCoeff = 0 := by simp [q,hc]
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero (a := fun _ : Unit => q) (fun _ => hq)
  unfold normalizedBinomial
  change (MvPowerSeries.subst (fun _ : Unit => q) (binomialFormalSeries a)).truncTotal n = _
  rw [truncTotal_subst_eq_truncTotal_sum_subst hs (fun _ => hq)]
  apply congrArg (MvPowerSeries.truncTotal n)
  apply Finset.sum_congr rfl
  intro j _
  rw [binomial_homogeneous_eq, ← MvPowerSeries.substAlgHom_apply hs, map_mul, map_pow]
  simp only [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_C, Algebra.algebraMap_self, RingHom.id_apply]
