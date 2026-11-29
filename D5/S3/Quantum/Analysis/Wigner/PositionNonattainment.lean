/- GID: D5/S3/Quantum/Analysis/Wigner/PositionNonattainment
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/PositionNonattainment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Hilbert–Schmidt operator weakly commuting with position vanishes. -/

import D5.S3.Quantum.Analysis.Wigner.PositionCommutator
import D5.S3.Quantum.Analysis.Wigner.ThermalState
import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondShearObstruction4D
import D5.S3.Quantum.Analysis.TraceClass.GeneralProduct
import OmegaBuild.Commands

/-! # Nonattainment from the bounded position resolvent -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)
local notation "H₁" => Lp ℂ 2 μ
local notation "Op" => H₁ →L[ℂ] H₁

private def resolvent (x : ℝ) : ℂ := ((x : ℂ) + Complex.I)⁻¹

private theorem resolvent_denom_ne (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

private theorem resolvent_continuous : Continuous resolvent :=
  (Complex.continuous_ofReal.add continuous_const).inv₀ resolvent_denom_ne

private theorem resolvent_norm (x : ℝ) : ‖resolvent x‖ ≤ 1 := by
  rw [resolvent, norm_inv, inv_le_one₀ (norm_pos_iff.mpr (resolvent_denom_ne x))]
  have h : ‖(x : ℂ) + Complex.I‖ ^ 2 = x ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  nlinarith [norm_nonneg ((x : ℂ) + Complex.I)]

private theorem resolvent_mul (x : ℝ) : (x : ℂ) * resolvent x = 1 - Complex.I * resolvent x := by
  unfold resolvent
  field_simp [resolvent_denom_ne x]
  ring

private theorem memLp_resolvent_mul (v : H₁) :
    MemLp (fun x : ℝ => resolvent x * v x) 2 μ :=
  (Lp.memLp v).of_le_mul (c := 1)
    (resolvent_continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (resolvent_norm x) (norm_nonneg _))

private theorem memLp_conj_resolvent_mul (v : H₁) :
    MemLp (fun x : ℝ => conj (resolvent x) * v x) 2 μ :=
  (Lp.memLp v).of_le_mul (c := 1)
    ((Complex.continuous_conj.comp resolvent_continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v))
    (.of_forall fun x => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (resolvent_norm x) (norm_nonneg _))

private theorem position_resolvent {u v : H₁}
    (hv : (v : ℝ → ℂ) =ᵐ[μ] fun x => resolvent x * u x) :
    ∃ h : MemLp (fun x : ℝ => (x : ℂ) * v x) 2 μ,
      positionMul v h = u - Complex.I • v := by
  have he : (fun x : ℝ => (x : ℂ) * v x) =ᵐ[μ] (fun x => u x - Complex.I * v x) := by
    filter_upwards [hv] with x hx
    rw [hx, ← mul_assoc, resolvent_mul]
    ring
  have hm := ((Lp.memLp u).sub ((Lp.memLp v).const_mul Complex.I)).ae_eq he.symm
  refine ⟨hm, ?_⟩
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, he, Lp.coeFn_sub u (Complex.I • v), Lp.coeFn_smul Complex.I v]
    with x hx ha hb hc
  change (positionMul v hm : ℝ → ℂ) x = _ at hx
  rw [hx, ha, hb]
  change u x - _ = u x - (Complex.I • v) x
  rw [hc]
  rfl

private theorem position_conj_resolvent {u v : H₁}
    (hv : (v : ℝ → ℂ) =ᵐ[μ] fun x => conj (resolvent x) * u x) :
    ∃ h : MemLp (fun x : ℝ => (x : ℂ) * v x) 2 μ,
      positionMul v h = u + Complex.I • v := by
  have he : (fun x : ℝ => (x : ℂ) * v x) =ᵐ[μ] (fun x => u x + Complex.I * v x) := by
    filter_upwards [hv] with x hx
    have hr := congrArg (starRingEnd ℂ) (resolvent_mul x)
    simp only [map_mul, map_sub, map_one, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, sub_neg_eq_add] at hr
    rw [hx, ← mul_assoc, hr]
    ring
  have hm := ((Lp.memLp u).add ((Lp.memLp v).const_mul Complex.I)).ae_eq he.symm
  refine ⟨hm, ?_⟩
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, he, Lp.coeFn_add u (Complex.I • v), Lp.coeFn_smul Complex.I v]
    with x hx ha hb hc
  change (positionMul v hm : ℝ → ℂ) x = _ at hx
  rw [hx, ha, hb]
  change u x + _ = u x + (Complex.I • v) x
  rw [hc]
  rfl

private theorem resolvent_commutes_pairs {T : Op}
    (h : ∀ (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
      (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ),
      ⟪positionMul f hf, T g⟫_ℂ = ⟪f, T (positionMul g hg)⟫_ℂ)
    {u v f g : H₁}
    (hf : (f : ℝ → ℂ) =ᵐ[μ] fun x => conj (resolvent x) * u x)
    (hg : (g : ℝ → ℂ) =ᵐ[μ] fun x => resolvent x * v x) :
    ⟪u, T g⟫_ℂ = ⟪f, T v⟫_ℂ := by
  obtain ⟨hf', hF⟩ := position_conj_resolvent hf
  obtain ⟨hg', hG⟩ := position_resolvent hg
  have he := h f g hf' hg'
  rw [hF, hG, map_sub, map_smul, inner_sub_right, inner_add_left, inner_smul_left,
    inner_smul_right, Complex.conj_I] at he
  linear_combination he

/-- Position multiplication of a Schwartz test vector. -/
def positionTest (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) f

theorem positionTest_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : positionTest f x = (x : ℂ) * f x := by
  have h : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  rw [positionTest, SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul]

/-- The graph of position multiplication on Schwartz vectors. -/
def positionGraphCore : Set (H₁ × H₁) :=
  Set.range fun f : 𝓢(ℝ, ℂ) => (f.toLp 2 μ, (positionTest f).toLp 2 μ)

/-- Schwartz vectors are dense in the first position domain in the graph norm. -/
theorem position_graph_mem_closure (f : H₁)
    (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ) :
    (f, positionMul f hf) ∈ closure positionGraphCore := by
  let hm : MemLp resolvent ∞ μ := memLp_top_of_bound resolvent_continuous.aestronglyMeasurable 1
    (.of_forall resolvent_norm)
  let R := mulOp μ resolvent hm
  let G (u : H₁) := (R u, u - Complex.I • R u)
  have hscale : Continuous (fun u : H₁ => Complex.I • R u) := by
    fun_prop
  have hG : Continuous G := R.continuous.prodMk (continuous_id.sub hscale)
  let S : Set H₁ := {u | ∃ g : ℝ → ℂ, (u : ℝ → ℂ) =ᵐ[μ] g ∧
    HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g}
  have hS : Dense S := Lp.dense_hasCompactSupport_contDiff (by norm_num)
  have hg : G '' S ⊆ positionGraphCore := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨g, hg, hgc, hgs⟩ := hu
    have hr : ContDiff ℝ (⊤ : ℕ∞) resolvent :=
      (Complex.ofRealCLM.contDiff.add contDiff_const).inv resolvent_denom_ne
    let φ := (hgc.mul_left (f := resolvent)).toSchwartzMap (hr.mul hgs)
    have hR : R u = φ.toLp 2 μ := by
      apply Lp.ext
      filter_upwards [mulOp_ae μ resolvent hm u, φ.coeFn_toLp 2 μ, hg] with x hx hy hz
      change (R u : ℝ → ℂ) x = _ at hx
      rw [hx, hy, hz]
      rfl
    have hpos : u - Complex.I • R u = (positionTest φ).toLp 2 μ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub u (Complex.I • R u), Lp.coeFn_smul Complex.I (R u),
        mulOp_ae μ resolvent hm u, (positionTest φ).coeFn_toLp 2 μ, hg]
        with x hx hy hz hw ha
      change (R u : ℝ → ℂ) x = _ at hz
      rw [hx, hw, positionTest_apply]
      change u x - (Complex.I • R u) x = (x : ℂ) * (resolvent x * g x)
      rw [hy]
      change u x - Complex.I * (R u) x = _
      rw [hz, ha, ← mul_assoc (x : ℂ), resolvent_mul]
      ring
    exact ⟨φ, Prod.ext hR.symm hpos.symm⟩
  let u := positionMul f hf + Complex.I • f
  have hR : R u = f := by
    apply Lp.ext
    filter_upwards [mulOp_ae μ resolvent hm u, Lp.coeFn_add (positionMul f hf) (Complex.I • f),
      Lp.coeFn_smul Complex.I f, hf.coeFn_toLp] with x hx hu hi hxf
    change (R u : ℝ → ℂ) x = _ at hx
    change (u : ℝ → ℂ) x = _ at hu
    change (positionMul f hf : ℝ → ℂ) x = _ at hxf
    rw [hx, hu]
    change resolvent x * (positionMul f hf x + (Complex.I • f) x) = f x
    rw [hi, hxf]
    change resolvent x * ((x : ℂ) * f x + Complex.I * f x) = f x
    rw [← add_mul, ← mul_assoc, resolvent, inv_mul_cancel₀ (resolvent_denom_ne x), one_mul]
  have hEq : G u = (f, positionMul f hf) := by
    simp only [G, hR, u, add_sub_cancel_right]
  rw [← hEq]
  exact closure_mono hg (mem_closure_image hG.continuousAt (hS u))

/-- Any bounded equality of position commutator pairings on Schwartz tests
extends to all pairs in the first position domain. -/
theorem position_commutator_extend_from_schwartz {T C : Op}
    (h : ∀ f g : 𝓢(ℝ, ℂ), ⟪f.toLp 2 μ, C (g.toLp 2 μ)⟫_ℂ =
      ⟪(positionTest f).toLp 2 μ, T (g.toLp 2 μ)⟫_ℂ -
      ⟪f.toLp 2 μ, T ((positionTest g).toLp 2 μ)⟫_ℂ)
    (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
    (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ) :
    ⟪f, C g⟫_ℂ = ⟪positionMul f hf, T g⟫_ℂ - ⟪f, T (positionMul g hg)⟫_ℂ := by
  let L (a b : H₁ × H₁) := ⟪a.1, C b.1⟫_ℂ
  let R (a b : H₁ × H₁) := ⟪a.2, T b.1⟫_ℂ - ⟪a.1, T b.2⟫_ℂ
  have hL : Continuous (Function.uncurry L) :=
    (continuous_fst.fst).inner (C.continuous.comp continuous_snd.fst)
  have hR : Continuous (Function.uncurry R) :=
    ((continuous_fst.snd).inner (T.continuous.comp continuous_snd.fst)).sub
      ((continuous_fst.fst).inner (T.continuous.comp continuous_snd.snd))
  have he : ∀ a ∈ positionGraphCore, ∀ b ∈ positionGraphCore, L a b = R a b := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact h a b
  exact eqOn_closure₂ he hL hR _ (position_graph_mem_closure f hf) _
    (position_graph_mem_closure g hg)

private theorem kernel_op_zero_ae {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 μ₂)
    (h : integralKernelOp μ K hK = 0) : K =ᵐ[μ₂] 0 := by
  obtain ⟨w, b, hw⟩ := position_basis
  have : Countable w := hw
  have he := integralKernelOp_basis_sq μ b K hK
  rw [h] at he
  have hi := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  have hz : (∫ xy, ‖K xy‖ ^ 2 ∂μ₂) = 0 := by simpa using he.symm
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 hz
  filter_upwards [ha] with xy hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

private theorem ae_offDiagonal : ∀ᵐ xy : ℝ × ℝ ∂μ₂, xy.1 ≠ xy.2 := by
  apply (ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
  exact .of_forall fun x => by
    rw [ae_iff]
    simp

/-- A square-integrable kernel weakly commuting with multiplication by position
on its first L² domain induces the zero operator. -/
theorem position_commuting_kernel_zero {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 μ₂)
    (h : ∀ (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
      (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ),
      let T := integralKernelOp μ K hK
      ⟪positionMul f hf, T g⟫_ℂ = ⟪f, T (positionMul g hg)⟫_ℂ) :
    integralKernelOp μ K hK = 0 := by
  let T := integralKernelOp μ K hK
  let J (xy : ℝ × ℝ) := (resolvent xy.1 - resolvent xy.2) * K xy
  have hJ : MemLp J 2 μ₂ := hK.of_le_mul (c := 2)
    (((resolvent_continuous.comp continuous_fst).sub
      (resolvent_continuous.comp continuous_snd)).aestronglyMeasurable.mul
        hK.aestronglyMeasurable) (.of_forall fun xy => by
          change ‖(resolvent xy.1 - resolvent xy.2) * K xy‖ ≤ _
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          linarith [norm_sub_le (resolvent xy.1) (resolvent xy.2),
            resolvent_norm xy.1, resolvent_norm xy.2])
  have hzero : integralKernelOp μ J hJ = 0 := by
    ext1 v
    apply ext_inner_left ℂ
    intro u
    let f := (memLp_conj_resolvent_mul u).toLp _
    let g := (memLp_resolvent_mul v).toLp _
    have hf := (memLp_conj_resolvent_mul u).coeFn_toLp
    have hg := (memLp_resolvent_mul v).coeFn_toLp
    have he := resolvent_commutes_pairs (u := u) (v := v) (f := f) (g := g) h hf hg
    rw [integralKernelOp_inner, integralKernelOp_inner] at he
    have hfst : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) μ₂ μ :=
      quasiMeasurePreserving_fst
    have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) μ₂ μ :=
      quasiMeasurePreserving_snd
    have hpair (a b : H₁) : Integrable (fun xy : ℝ × ℝ => conj (a xy.1) * K xy * b xy.2) μ₂ := by
      have ha := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).1 (Lp.memLp a)
      have hb := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable b)).1 (Lp.memLp b)
      have hm : MemLp (fun xy : ℝ × ℝ => conj (a xy.1) * b xy.2) 2 μ₂ := by
        apply (memLp_two_iff_integrable_sq_norm
          ((Lp.memLp a).star.aestronglyMeasurable.comp_fst.mul
            (Lp.aestronglyMeasurable b).comp_snd)).2
        simpa only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star, mul_pow] using ha.mul_prod hb
      convert hK.integrable_mul hm using 1
      funext xy
      simp only [Pi.mul_apply]
      ring
    rw [_root_.zero_apply, inner_zero_right, integralKernelOp_inner]
    have hz : (∫ xy : ℝ × ℝ, conj (f xy.1) * K xy * v xy.2 ∂μ₂) -
        (∫ xy : ℝ × ℝ, conj (u xy.1) * K xy * g xy.2 ∂μ₂) = 0 := sub_eq_zero.mpr he.symm
    rw [← hz,
      ← integral_sub (hpair f v) (hpair u g)]
    apply integral_congr_ae
    filter_upwards [hfst.ae hf, hsnd.ae hg] with xy hfx hgy
    change f xy.1 = _ at hfx
    change g xy.2 = _ at hgy
    rw [hfx, hgy]
    simp only [J, map_mul, starRingEnd_apply, star_star]
    ring
  have hKzero : K =ᵐ[μ₂] 0 := by
    filter_upwards [kernel_op_zero_ae hJ hzero, ae_offDiagonal] with xy hz hne
    have hneq : resolvent xy.1 ≠ resolvent xy.2 := by
      intro heq
      apply hne
      exact Complex.ofReal_injective (add_right_cancel (inv_injective heq))
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hneq)
  exact (integralKernelOp_congr_ae μ hK (by simp) hKzero).trans (by
    ext1 f
    apply Lp.ext
    filter_upwards [integralKernelOp_ae μ (0 : ℝ × ℝ → ℂ) (by simp) f, Lp.coeFn_zero ℂ 2 μ]
      with x hx hy
    have hx' : (integralKernelOp μ (0 : ℝ × ℝ → ℂ) (by simp) f : ℝ → ℂ) x = 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using hx
    exact hx'.trans hy.symm)

private def CommutesWithPosition (T : Op) : Prop :=
  ∀ (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
    (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ),
    ⟪positionMul f hf, T g⟫_ℂ = ⟪f, T (positionMul g hg)⟫_ℂ

private theorem position_commuting_hs_zero {T : Op} (ht : IsHilbertSchmidt T)
    (h : CommutesWithPosition T) : T = 0 := by
  obtain ⟨K, hK, hEq⟩ := hilbertSchmidt_has_integral_kernel μ T ht
  have hC : CommutesWithPosition (integralKernelOp μ K hK) := hEq.symm ▸ h
  exact hEq ▸ position_commuting_kernel_zero hK hC

private theorem traceClass_hilbertSchmidt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (ht : IsTraceClass T) : IsHilbertSchmidt T := by
  obtain ⟨_, hright, hfactor⟩ := isHilbertSchmidt_polarFactor_mul_sqrt_abs_and_sqrt_abs ht
  rw [← hfactor]
  exact isHilbertSchmidt_mul_left hright

/-- A trace-one operator cannot have zero weak position commutator on the
first position domain. -/
theorem trace_one_position_noncommuting {T : Op} (ht : IsTraceClass T) (htrace : trace T ht = 1) :
    ¬ (∀ (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
      (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ),
        ⟪positionMul f hf, T g⟫_ℂ = ⟪f, T (positionMul g hg)⟫_ℂ) := by
  intro h
  have hT := position_commuting_hs_zero (traceClass_hilbertSchmidt ht) h
  subst T
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [trace_eq_of_hilbertBasis_of_nonneg (le_refl 0) ht b] at htrace
  simp at htrace

private theorem trace_star_mul_re_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {C : H →L[ℂ] H}
    (hC : IsHilbertSchmidt C) (hn : C ≠ 0) :
    0 < (trace (star C * C) (isTraceClass_star_mul_self_of_isHilbertSchmidt hC)).re := by
  obtain ⟨w, b, hb⟩ := hC
  let ht := isTraceClass_star_mul_self_of_isHilbertSchmidt (show IsHilbertSchmidt C from ⟨w, b, hb⟩)
  have hdiag (i : w) : ⟪b i, (star C * C) (b i)⟫_ℂ = (‖C (b i)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  change 0 < (trace (star C * C) ht).re
  rw [trace_eq_of_hilbertBasis_of_nonneg (star_mul_self_nonneg C) ht b]
  simp_rw [hdiag]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  obtain ⟨i, hi⟩ : ∃ i : w, C (b i) ≠ 0 := by
    by_contra! hz
    apply hn
    ext1 x
    have hs := (b.hasSum_repr x).mapL C
    simpa only [map_smul, hz, smul_zero, tsum_zero, _root_.zero_apply]
      using hs.tsum_eq.symm
  exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
    (hb.le_tsum i (fun _ _ => sq_nonneg _))

/-- If a trace-one state has Hilbert–Schmidt weak commutator extensions, its
commutator numerator is strictly positive. The position domain alone forces this. -/
theorem trace_one_commutator_numerator_pos {ρ Q P : Op}
    (hρ : IsTraceClass ρ) (htrace : trace ρ hρ = 1)
    (hQ : IsHilbertSchmidt Q) (hP : IsHilbertSchmidt P)
    (hpos : ∀ (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
      (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ),
      ⟪f, Q g⟫_ℂ = ⟪positionMul f hf, ρ g⟫_ℂ - ⟪f, ρ (positionMul g hg)⟫_ℂ) :
    0 < (trace (star Q * Q) (isTraceClass_star_mul_self_of_isHilbertSchmidt hQ)).re +
      (trace (star P * P) (isTraceClass_star_mul_self_of_isHilbertSchmidt hP)).re := by
  have hn : Q ≠ 0 := by
    intro he
    apply trace_one_position_noncommuting hρ htrace
    intro f g hf hg
    have h := hpos f g hf hg
    rw [he, _root_.zero_apply, inner_zero_right] at h
    exact sub_eq_zero.mp h.symm
  have hQpos := trace_star_mul_re_pos hQ hn
  by_cases he : P = 0
  · subst P
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H₁
    rw [trace_eq_of_hilbertBasis_of_nonneg (star_mul_self_nonneg (0 : Op)) _ b]
    simpa using hQpos
  · exact add_pos hQpos (trace_star_mul_re_pos hP he)

/-- A positive trace-one state's purity is strictly positive. -/
theorem positive_trace_one_purity {ρ : Op} (hp : 0 ≤ ρ)
    (hρ : IsTraceClass ρ) (htrace : trace ρ hρ = 1) :
    ∃ hz : IsTraceClass (ρ * ρ), 0 < (trace (ρ * ρ) hz).re := by
  have hn : ρ ≠ 0 := by
    intro he
    subst ρ
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H₁
    rw [trace_eq_of_hilbertBasis_of_nonneg (le_refl 0) hρ b] at htrace
    simp at htrace
  have hh := traceClass_hilbertSchmidt hρ
  have h := trace_star_mul_re_pos hh hn
  have hself : star ρ = ρ := (IsSelfAdjoint.of_nonneg hp).star_eq
  have he : star ρ * ρ = ρ * ρ := congrArg (· * ρ) hself
  exact he ▸ ⟨_, h⟩

end D5.S3.Quantum.Analysis.Wigner
