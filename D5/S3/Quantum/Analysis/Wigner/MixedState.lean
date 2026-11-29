/- GID: D5/S3/Quantum/Analysis/Wigner/MixedState
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/MixedState
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive trace-one realization of the exact thermal-packet Wigner mixtures. -/

import D5.S3.Quantum.Analysis.Wigner.PacketPureState
import D5.S3.Quantum.Analysis.Wigner.SmallQCSProfiles
import D5.S3.Quantum.Analysis.Wigner.ThermalState
import D5.S3.Quantum.Analysis.TraceClass.TraceAlgebra
import OmegaBuild.Commands

/-! # Operator realization of the exact thermal-packet profiles -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory Set InnerProductSpace NullConeGravity
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace D5.S3.Quantum.Analysis.Wigner

local notation "Position" => Lp ℂ 2 (volume : Measure ℝ)
local notation "Operator" => Position →L[ℂ] Position
local notation "μ" => (volume : Measure ℝ)

private theorem translated_pure_state {ψ : ℝ → ℂ} {v : Position}
    (hv : (v : ℝ → ℂ) =ᵐ[μ] ψ) (hn : ‖v‖ = 1) (d : ℝ) :
    ∃ hK : MemLp (positionTranslatedKernel d (pureKernel ψ)) 2 ((μ).prod μ),
      let T := integralKernelOp μ _ hK
      0 ≤ T ∧ ∃ hT : IsTraceClass T, trace T hT = 1 := by
  let q := measurePreserving_sub_right μ d
  let u := Lp.compMeasurePreserving (fun x => x - d) q v
  have hu : (u : ℝ → ℂ) =ᵐ[μ] (fun x => ψ (x - d)) :=
    (Lp.coeFn_compMeasurePreserving v q).trans (q.quasiMeasurePreserving.ae hv)
  have hK : MemLp (positionTranslatedKernel d (pureKernel ψ)) 2 ((μ).prod μ) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact memLp_pureKernel ((Lp.memLp u).ae_eq hu)
  refine ⟨hK, ?_⟩
  dsimp only
  have heq : integralKernelOp μ (positionTranslatedKernel d (pureKernel ψ)) hK =
      rankOne ℂ u u := rankOne_positionKernel hu hK
  rw [heq]
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self u), ?_⟩
  obtain ⟨hT, htr⟩ := rankOne_trace u
  refine ⟨hT, ?_⟩
  have hnorm : ‖u‖ = 1 := (Lp.norm_compMeasurePreserving v q).trans hn
  simpa only [hnorm, one_pow, Complex.ofReal_one] using htr

private theorem kernelOp_weighted_sum {ι : Type*} [Fintype ι]
    (K : ι → ℝ × ℝ → ℂ) (hK : ∀ i, MemLp (K i) 2 ((μ).prod μ)) (c : ι → ℂ)
    (hS : MemLp (fun xy => ∑ i, c i * K i xy) 2 ((μ).prod μ)) :
    integralKernelOp μ _ hS = ∑ i, c i • integralKernelOp μ (K i) (hK i) := by
  classical
  ext1 v
  simp only [sum_apply, smul_apply]
  apply Lp.ext
  have hv : ∀ᵐ x ∂μ, ∀ i, (integralKernelOp μ (K i) (hK i) v) x =
      ∫ y, K i (x, y) * v y :=
    ae_all_iff.2 fun i => integralKernelOp_ae μ (K i) (hK i) v
  have hi : ∀ᵐ x ∂μ, ∀ i, Integrable (fun y => K i (x, y) * v y) μ := by
    apply ae_all_iff.2
    intro i
    have hm := (hK i).aestronglyMeasurable.prodMk_left
    have hsq := (memLp_two_iff_integrable_sq_norm (hK i).aestronglyMeasurable).1 (hK i)
    filter_upwards [hm, hsq.prod_right_ae] with x hx hxi
    exact ((memLp_two_iff_integrable_sq_norm hx).2 hxi).integrable_mul (Lp.memLp v)
  filter_upwards [integralKernelOp_ae μ _ hS v,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • integralKernelOp μ (K i) (hK i) v),
    ae_all_iff.2 (fun i => Lp.coeFn_smul (c i) (integralKernelOp μ (K i) (hK i) v)), hv, hi]
    with x hleft hright hsmul hx hint
  rw [hleft, hright]
  simp only [hsmul, Pi.smul_apply, hx, smul_eq_mul]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
  simp_rw [integral_const_mul]

private theorem trace_weighted_sum {ι : Type*} (T : ι → Operator) (c : ι → ℂ)
    (ht : ∀ i, IsTraceClass (T i)) (htrace : ∀ i, trace (T i) (ht i) = 1) (S : Finset ι) :
    ∃ hs : IsTraceClass (∑ i ∈ S, c i • T i), trace _ hs = ∑ i ∈ S, c i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨isTraceClass_zero, ?_⟩
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ Position
    rw [trace_eq_of_hilbertBasis_of_nonneg (le_refl 0) isTraceClass_zero b]
    simp
  | @insert i S hi ih =>
    obtain ⟨hS, he⟩ := ih
    simp only [Finset.sum_insert hi]
    refine ⟨isTraceClass_add (isTraceClass_smul _ (ht i)) hS, ?_⟩
    rw [trace_add (isTraceClass_smul (c i) (ht i)) hS, trace_smul (c i) (ht i),
      he, htrace, mul_one]

/-- The explicit mixed kernel defines a positive trace-class operator of trace one for all
mixture weights in the exact-profile construction. -/
theorem thermal_packet_state {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 1 ≤ s)
    {ψ : ℝ → ℂ} {v : Position} (hv : (v : ℝ → ℂ) =ᵐ[μ] ψ) (hn : ‖v‖ = 1)
    (d : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ hK : MemLp (thermalPacketKernel (k := k) s ψ d t) 2 ((μ).prod μ),
      let T := integralKernelOp μ _ hK
      0 ≤ T ∧ ∃ hT : IsTraceClass T, trace T hT = 1 := by
  classical
  let K (i : Fin (k + 1)) := positionTranslatedKernel (d * (i.val : ℝ))
    (Fin.cons (α := fun _ => ℝ × ℝ → ℂ) (thermalKernel s) (fun _ => pureKernel ψ) i)
  let c (i : Fin (k + 1)) :=
    (1 - t) * Fin.cons (α := fun _ => ℝ) 1 (fun _ => 0) i +
      t * Fin.cons (α := fun _ => ℝ) (1 / 2) (fun _ => 1 / (2 * (k : ℝ))) i
  have hc₀ : c 0 = 1 - t / 2 := by simp [c]; ring
  have hcS (i : Fin k) : c i.succ = t / (2 * (k : ℝ)) := by simp [c, div_eq_mul_inv]
  have hc (i : Fin (k + 1)) : 0 ≤ c i := by
    cases i using Fin.cases with
    | zero => rw [hc₀]; linarith [ht.2]
    | succ i => rw [hcS]; exact div_nonneg ht.1 (by positivity)
  have hcsum : (∑ i, c i) = 1 := by
    rw [Fin.sum_univ_succ, hc₀]
    simp_rw [hcS]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  have hstates (i : Fin (k + 1)) :
      ∃ hK : MemLp (K i) 2 ((μ).prod μ),
        let T := integralKernelOp μ _ hK
        0 ≤ T ∧ ∃ hT : IsTraceClass T, trace T hT = 1 := by
    cases i using Fin.cases with
    | zero =>
      have h0 : K 0 = thermalKernel s := by
        funext xy
        simp [K, positionTranslatedKernel]
      simpa only [h0] using ⟨memLp_thermalKernel hs, thermal_state hs⟩
    | succ i => exact translated_pure_state hv hn (d * (i.succ.val : ℝ))
  choose hK hp hT htrace using hstates
  let T (i : Fin (k + 1)) := integralKernelOp μ (K i) (hK i)
  have hS : MemLp (thermalPacketKernel (k := k) s ψ d t) 2 ((μ).prod μ) :=
    memLp_finsetSum Finset.univ (fun i _ => (hK i).const_smul (c i : ℂ))
  refine ⟨hS, ?_⟩
  dsimp only
  rw [show integralKernelOp μ _ hS = ∑ i, (c i : ℂ) • T i from
    kernelOp_weighted_sum K hK (fun i => (c i : ℂ)) hS]
  refine ⟨Finset.sum_nonneg (fun i _ => ?_), ?_⟩
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hp i)).smul_of_nonneg
      (by exact_mod_cast hc i)
  · obtain ⟨hW, hw⟩ := trace_weighted_sum T (fun i => (c i : ℂ)) hT htrace Finset.univ
    refine ⟨hW, ?_⟩
    simpa only [← Complex.ofReal_sum, hcsum, Complex.ofReal_one] using hw

/-- At each prescribed absolute Wigner mass, the exact profile comes from a positive
trace-one state. The bound here is on the actual kernel transform's derivative ratio. -/
theorem exact_wigner_mass_state {N E : ℝ} (hN : 1 ≤ N) (hE : 0 < E) :
    ∃ (s : ℝ) (_ : 1 < s) (m : ℕ) (a : Fin m → ℝ) (r : ℝ)
      (_ : ‖packetSumVector a r‖ = 1) (k : ℕ) (_ : 0 < k) (d : ℝ) (_ : 0 < d)
      (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1)
      (hK : MemLp (thermalPacketKernel (k := k) s (packetSum a r) d t) 2 ((μ).prod μ)),
      let K := thermalPacketKernel (k := k) s (packetSum a r) d t
      let T := integralKernelOp μ K hK
      let F := fun z => (wigner K z).re
      (0 ≤ T ∧ ∃ hT : IsTraceClass T, trace T hT = 1) ∧
        (∫ z, ‖F z‖) = N ∧ 0 < (∫ z, (F z) ^ 2) ∧
        (∑ j, ∫ z, (fderiv ℝ F z (quadratureDirections j)) ^ 2) <
          2 * E * ∫ z, (F z) ^ 2 := by
  obtain ⟨s, hs, m, a, r, hn, k, hk, d, hd, t, ht, hprofile⟩ :=
    thermal_packet_exact_profile hN hE
  obtain ⟨hK, hstate⟩ := thermal_packet_state hk hs.le (packetSumVector_ae a r) hn d ht
  exact ⟨s, hs, m, a, r, hn, k, hk, d, hd, t, ht, hK, hstate, hprofile⟩

end D5.S3.Quantum.Analysis.Wigner
