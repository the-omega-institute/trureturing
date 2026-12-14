/- GID: D5/S3/Analytic/Fourier/CauchyCompound/CoordinateAction
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/CoordinateAction
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Bounded actions in individual coordinates of finite product L². -/

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # Bounded coordinate actions on complex product L² -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.CoordinateAction

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

/-- The product measure with a copy of the same scalar measure in every slot. -/
abbrev productMeasure (ι : Type*) [Fintype ι] (μ : Measure α) : Measure (ι → α) :=
  Measure.pi fun _ => μ

variable {μ : Measure α} [IsFiniteMeasure μ]

theorem ae_eval_prod {f g : ι → α → ℂ}
    (h : ∀ i, f i =ᵐ[μ] g i) :
    (fun x : ι → α => ∏ i, f i (x i)) =ᵐ[productMeasure ι μ]
      fun x => ∏ i, g i (x i) := by
  filter_upwards [ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) i).ae (h i)] with x hx
  exact Finset.prod_congr rfl fun i _ => hx i

private theorem pure_memLp (f : ι → Lp ℂ 2 μ) :
    MemLp (fun x : ι → α => ∏ i, f i (x i)) 2 (productMeasure ι μ) := by
  have hm : StronglyMeasurable (fun x : ι → α => ∏ i, f i (x i)) := by
    exact (Finset.measurable_prod Finset.univ fun i _ =>
      (Lp.stronglyMeasurable (f i)).measurable.comp (measurable_pi_apply i)).stronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simpa only [norm_prod, Finset.prod_pow] using
    (Integrable.fintype_prod (ι := ι) fun i =>
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f i))).mp (Lp.memLp (f i)))

/-- The L² vector represented by a product of one-coordinate L² vectors. -/
def pure (f : ι → Lp ℂ 2 μ) : Lp ℂ 2 (productMeasure ι μ) :=
  (pure_memLp f).toLp _

theorem pure_ae (f : ι → Lp ℂ 2 μ) :
    (pure f : (ι → α) → ℂ) =ᵐ[productMeasure ι μ] fun x => ∏ i, f i (x i) :=
  (pure_memLp f).coeFn_toLp

private theorem pure_indicator (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i)) :
    pure (fun i => indicatorConstLp 2 (hs i) (measure_ne_top μ _) (1 : ℂ)) =
      indicatorConstLp 2 (MeasurableSet.univ_pi hs)
        (measure_ne_top (productMeasure ι μ) _) (1 : ℂ) := by
  classical
  apply Lp.ext
  refine (pure_ae _).trans ((ae_eval_prod fun i => indicatorConstLp_coeFn).trans ?_)
  have h := @indicatorConstLp_coeFn _ ℂ _ 2 (productMeasure ι μ) _ (univ.pi s)
    (MeasurableSet.univ_pi hs) (measure_ne_top _ _) 1
  refine EventuallyEq.trans ?_ h.symm
  apply ae_of_all
  intro x
  change (∏ i, (s i).indicator (fun _ => (1 : ℂ)) (x i)) =
    (univ.pi s).indicator (fun _ => (1 : ℂ)) x
  by_cases hx : x ∈ univ.pi s
  · simp [hx, fun i => mem_univ_pi.mp hx i]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt mem_univ_pi.mpr hx)
    rw [indicator_of_notMem hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

/-- Products of one-coordinate L² vectors have dense complex linear span. -/
theorem denseSpan_pure :
    Dense ((Submodule.span ℂ (range (pure (ι := ι) (μ := μ)))) :
      Set (Lp ℂ 2 (productMeasure ι μ))) := by
  let S := Submodule.span ℂ (range (pure (ι := ι) (μ := μ)))
  change Dense (S : Set (Lp ℂ 2 (productMeasure ι μ)))
  suffices h : S.topologicalClosure = ⊤ by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, h, Submodule.top_coe]
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply le_antisymm ?_ bot_le
  intro f hf
  have hfint : Integrable f (productMeasure ι μ) :=
    integrableOn_univ.mp (integrableOn_Lp_of_measure_ne_top f (by norm_num) (measure_ne_top _ _))
  have hz : (productMeasure ι μ).withDensityᵥ f = 0 := by
    have hrect : ∀ s ∈ univ.pi '' univ.pi (fun _ : ι => {s : Set α | MeasurableSet s}),
        (productMeasure ι μ).withDensityᵥ f s = (0 : VectorMeasure (ι → α) ℂ) s := by
      rintro _ ⟨s, hs, rfl⟩
      have hmem := Submodule.subset_span (R := ℂ)
        (mem_range_self (f := pure (μ := μ)) (fun i => indicatorConstLp 2
          (hs i (mem_univ i)) (measure_ne_top μ _) (1 : ℂ)))
      rw [pure_indicator] at hmem
      rw [withDensityᵥ_apply hfint (MeasurableSet.univ_pi fun i => hs i (mem_univ i)),
        zero_apply, ← L2.inner_indicatorConstLp_one
          (MeasurableSet.univ_pi fun i => hs i (mem_univ i)) (measure_ne_top _ _)]
      exact (S.mem_orthogonal f).mp hf _ hmem
    exact VectorMeasure.ext_of_generateFrom _ hrect generateFrom_pi.symm isPiSystem_pi
      (hrect univ ⟨fun _ => univ, by simp, by simp⟩)
  apply (Submodule.mem_bot ℂ).mpr
  apply Lp.ext
  refine (hfint.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_).trans
    (Lp.coeFn_zero ℂ 2 _).symm
  rw [← withDensityᵥ_apply hfint hs, hz, zero_apply]


variable [DecidableEq ι]

private abbrev Rest (j : ι) := {i // i ≠ j} → α

private instance singletonSlot (j : ι) : Unique {i // ¬ i ≠ j} where
  default := ⟨j, not_not_intro rfl⟩
  uniq i := Subtype.ext (not_ne_iff.mp i.property)

private def split (j : ι) : (ι → α) ≃ᵐ Rest (α := α) j × α :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => α) (· ≠ j)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique {i // ¬ i ≠ j} α))

private theorem split_preserving (j : ι) :
    MeasurePreserving (split (α := α) j) (productMeasure ι μ)
      ((productMeasure {i // i ≠ j} μ).prod μ) := by
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (· ≠ j)
  have hF : Subtype.fintype (fun i : ι => ¬ i ≠ j) =
      (Unique.fintype : Fintype {i : ι // ¬ i ≠ j}) := Subsingleton.elim _ _
  rw [hF] at h
  exact ((MeasurePreserving.id _).prod (measurePreserving_funUnique μ {i // ¬ i ≠ j})).comp h

omit [Fintype ι] in
private theorem split_symm_same (j : ι) (y : Rest (α := α) j) (t : α) :
    (split j).symm (y, t) j = t := by
  change (if h : j ≠ j then y ⟨j, h⟩ else t) = t
  simp

omit [Fintype ι] in
private theorem split_symm_other {j i : ι} (hi : i ≠ j) (y : Rest (α := α) j) (t : α) :
    (split j).symm (y, t) i = y ⟨i, hi⟩ := by
  change (if h : i ≠ j then y ⟨i, h⟩ else t) = _
  simp [hi]

private abbrev H (ι : Type*) [Fintype ι] (μ : Measure α) := Lp ℂ 2 (productMeasure ι μ)

private theorem section_ae {j : ι} {f g : (ι → α) → ℂ}
    (h : f =ᵐ[productMeasure ι μ] g) :
    ∀ᵐ y ∂productMeasure {i // i ≠ j} μ,
      (fun t => f ((split j).symm (y, t))) =ᵐ[μ] fun t => g ((split j).symm (y, t)) :=
  Measure.ae_ae_of_ae_prod
    (((split_preserving (μ := μ) j).symm (split j)).quasiMeasurePreserving.ae h)

private theorem pure_section (j : ι) (f : ι → Lp ℂ 2 μ) :
    ∀ᵐ y ∂productMeasure {i // i ≠ j} μ, let c : ℂ := ∏ i : {i // i ≠ j}, f i (y i)
      (fun t => pure f ((split j).symm (y, t))) =ᵐ[μ] fun t => c * f j t := by
  filter_upwards [section_ae (j := j) (pure_ae f)] with y hy
  refine hy.mono fun t ht => ?_
  rw [ht]
  change (∏ i, f i ((split j).symm (y, t) i)) = _
  rw [Fintype.prod_eq_mul_prod_compl j, split_symm_same, mul_comm]
  congr 1
  rw [Finset.prod_subtype (p := (· ≠ j)) {j}ᶜ (fun i => by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg (f i) (split_symm_other i.property y t)

private def graph (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Submodule ℂ (H ι μ × H ι μ) where
  carrier := {p | ∀ᵐ y ∂productMeasure {i // i ≠ j} μ, ∃ v : Lp ℂ 2 μ,
    (fun t => p.1 ((split j).symm (y, t))) =ᵐ[μ] v ∧
    (fun t => p.2 ((split j).symm (y, t))) =ᵐ[μ] B v}
  zero_mem' := by
    filter_upwards [section_ae (j := j) (Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := productMeasure ι μ))] with y hy
    refine ⟨0, hy.trans (Lp.coeFn_zero ℂ 2 _).symm, ?_⟩
    rw [map_zero]
    exact hy.trans (Lp.coeFn_zero ℂ 2 _).symm
  add_mem' := by
    intro p q hp hq
    filter_upwards [hp, hq, section_ae (j := j) (Lp.coeFn_add p.1 q.1),
      section_ae (j := j) (Lp.coeFn_add p.2 q.2)] with y hp hq ha hb
    obtain ⟨v, hv, hv'⟩ := hp
    obtain ⟨w, hw, hw'⟩ := hq
    refine ⟨v + w, ha.trans ((hv.add hw).trans (Lp.coeFn_add v w).symm), ?_⟩
    rw [map_add]
    exact hb.trans ((hv'.add hw').trans (Lp.coeFn_add (B v) (B w)).symm)
  smul_mem' := by
    intro a p hp
    filter_upwards [hp, section_ae (j := j) (Lp.coeFn_smul a p.1),
      section_ae (j := j) (Lp.coeFn_smul a p.2)] with y hp ha hb
    obtain ⟨v, hv, hv'⟩ := hp
    refine ⟨a • v, ha.trans ((hv.const_smul a).trans (Lp.coeFn_smul a v).symm), ?_⟩
    rw [map_smul]
    exact hb.trans ((hv'.const_smul a).trans (Lp.coeFn_smul a (B v)).symm)

private theorem pure_mem_graph (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (f : ι → Lp ℂ 2 μ) :
    (pure f, pure (Function.update f j (B (f j)))) ∈ graph j B := by
  let g := Function.update f j (B (f j))
  change ∀ᵐ y ∂productMeasure {i // i ≠ j} μ, ∃ v : Lp ℂ 2 μ,
    (fun t => pure f ((split j).symm (y, t))) =ᵐ[μ] v ∧
    (fun t => pure g ((split j).symm (y, t))) =ᵐ[μ] B v
  have hprod : ∀ y : Rest (α := α) j,
      (∏ i : {i // i ≠ j}, g i (y i)) = ∏ i : {i // i ≠ j}, f i (y i) := by
    intro y
    exact Finset.prod_congr rfl fun i _ => by simp [g, Function.update_of_ne i.property]
  filter_upwards [pure_section j f, pure_section j g] with y hf hg
  let c : ℂ := ∏ i : {i // i ≠ j}, f i (y i)
  refine ⟨c • f j, hf.trans (Lp.coeFn_smul c (f j)).symm, ?_⟩
  rw [map_smul]
  apply hg.trans
  rw [hprod, show g j = B (f j) from Function.update_self j _ _]
  exact (Lp.coeFn_smul c (B (f j))).symm

theorem norm_sq_eq_integral {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

private theorem graph_norm (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (p : graph j B) : ‖p.val.2‖ ≤ ‖B‖ * ‖p.val.1‖ := by
  let ν := productMeasure {i // i ≠ j} μ
  let q (F : H ι μ) := fun z : Rest (α := α) j × α => ‖F ((split j).symm z)‖ ^ 2
  have hp (F : H ι μ) : Integrable (q F) (ν.prod μ) :=
    ((split_preserving j).symm (split j)).integrable_comp_of_integrable
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F))
  have hn (F : H ι μ) : ‖F‖ ^ 2 = ∫ y, (∫ t, q F (y, t) ∂μ) ∂ν := by
    rw [norm_sq_eq_integral, ← integral_prod _ (hp F)]
    exact (((split_preserving (μ := μ) j).symm (split j)).integral_comp
      (split j).symm.measurableEmbedding _).symm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, hn, hn, ← integral_const_mul]
  refine integral_mono_ae (hp _).integral_prod_left
    ((hp _).integral_prod_left.const_mul _) ?_
  filter_upwards [p.property] with y hy
  obtain ⟨v, hv, hw⟩ := hy
  have hq (F : H ι μ) (w : Lp ℂ 2 μ)
      (h : (fun t => F ((split j).symm (y, t))) =ᵐ[μ] w) :
      (∫ t, q F (y, t) ∂μ) = ‖w‖ ^ 2 :=
    (integral_congr_ae (h.mono fun t ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)).trans
      (norm_sq_eq_integral w).symm
  rw [hq _ v hv, hq _ (B v) hw, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v) _

private def graphInput (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    graph j B →ₗ[ℂ] H ι μ :=
  (LinearMap.fst ℂ _ _).comp (graph j B).subtype

private def graphOutput (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    graph j B →ₗ[ℂ] H ι μ :=
  (LinearMap.snd ℂ _ _).comp (graph j B).subtype

private theorem dense_graphInput (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    DenseRange (graphInput j B) := by
  have hle : Submodule.span ℂ (range (pure (ι := ι) (μ := μ))) ≤
      (graphInput j B).range := Submodule.span_le.mpr ?_
  · exact denseSpan_pure.mono hle
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨_, pure_mem_graph j B f⟩, rfl⟩

/-- Extend the section action to a bounded operator on product L² by density. -/
def act (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : H ι μ →L[ℂ] H ι μ :=
  (graphOutput j B).extendOfNorm (graphInput j B)

/-- Acting in one slot increases the operator norm by at most the scalar bound. -/
theorem norm_act_le (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ‖act j B‖ ≤ ‖B‖ :=
  LinearMap.opNorm_extendOfNorm_le (dense_graphInput j B) (norm_nonneg _) (graph_norm j B)

/-- Acting on a simple product replaces the specified factor by its scalar image. -/
theorem act_pure (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : ι → Lp ℂ 2 μ) :
    act j B (pure f) = pure (Function.update f j (B (f j))) :=
  LinearMap.extendOfNorm_eq (dense_graphInput j B) ⟨‖B‖, graph_norm j B⟩
    ⟨_, pure_mem_graph j B f⟩


omit [DecidableEq ι] in
/-- Bounded operators on the product are determined by their values on simple products. -/
theorem eq_of_pure {F G : H ι μ →L[ℂ] H ι μ}
    (h : ∀ f, F (pure f) = G (pure f)) : F = G := by
  apply ContinuousLinearMap.ext
  intro x
  refine denseSpan_pure.induction ?_ (isClosed_eq F.continuous G.continuous) x
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    exact h f
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul a u _ hu => simp [hu]

/-- Composition in one slot is scalar composition in that slot. -/
theorem act_mul (j : ι) (B C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    act j (B * C) = act j B * act j C := by
  apply eq_of_pure
  intro f
  simp only [mul_apply_eq_comp, act_pure, Function.update_self,
    Function.update_idem]

/-- Actions in distinct slots commute for arbitrary scalar operators. -/
theorem act_commute {i j : ι} (hij : i ≠ j) (B C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Commute (act i B) (act j C) := by
  apply eq_of_pure
  intro f
  simp only [mul_apply_eq_comp, act_pure, Function.update_of_ne hij,
    Function.update_of_ne hij.symm]
  exact congrArg pure (Function.update_comm hij _ _ _).symm

private theorem pairwise_act (B : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    (univ : Set ι).Pairwise (fun i j => Commute (act i (B i)) (act j (B j))) :=
  fun _ _ _ _ h => act_commute h _ _

/-- Apply the assigned scalar operator in each selected slot. -/
def actOn (s : Finset ι) (B : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : H ι μ →L[ℂ] H ι μ :=
  s.noncommProd (fun i => act i (B i)) ((pairwise_act B).mono (subset_univ _))

/-- Every selected factor receives precisely its assigned scalar action. -/
theorem actOn_pure (s : Finset ι) (B : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (f : ι → Lp ℂ 2 μ) :
    actOn s B (pure f) = pure (fun i => if i ∈ s then B i (f i) else f i) := by
  induction s using Finset.induction_on with
  | empty => simp [actOn]
  | @insert j s hj ih =>
    unfold actOn
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, mul_apply_eq_comp]
    change act j (B j) (actOn s B (pure f)) = _
    rw [ih, act_pure]
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp [hj]
    · simp [h]

/-- The action on functions associated to a permutation of the factors. -/
def permuteLp (σ : Equiv.Perm ι) : H ι μ →ₗᵢ[ℂ] H ι μ :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm)
    (measurePreserving_piCongrLeft (fun _ => μ) σ.symm)

omit [DecidableEq ι] in
theorem permuteLp_pure (σ : Equiv.Perm ι) (f : ι → Lp ℂ 2 μ) :
    permuteLp σ (pure f) = pure (f ∘ σ.symm) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm
  have he : MeasurePreserving e (productMeasure ι μ) (productMeasure ι μ) :=
    measurePreserving_piCongrLeft (fun _ => μ) σ.symm
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (pure f) he).trans ?_
  filter_upwards [he.quasiMeasurePreserving.ae (pure_ae f), pure_ae (f ∘ σ.symm)]
    with x hx hy
  change pure f (e x) = pure (f ∘ σ.symm) x
  rw [hx, hy]
  calc
    _ = ∏ i, f (σ.symm i) (e x (σ.symm i)) := (Equiv.prod_comp σ.symm _).symm
    _ = _ := Finset.prod_congr rfl fun i _ => by
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp

/-- Permuting the factors carries a slot action to the action in its image slot. -/
theorem permuteLp_act (σ : Equiv.Perm ι) (j : ι) (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    (permuteLp σ).toContinuousLinearMap * act j B =
      act (σ j) B * (permuteLp σ).toContinuousLinearMap := by
  apply eq_of_pure
  intro f
  change permuteLp σ (act j B (pure f)) = act (σ j) B (permuteLp σ (pure f))
  rw [act_pure, permuteLp_pure, permuteLp_pure, act_pure]
  congr 1
  funext i
  by_cases h : i = σ j
  · subst i
    simp
  · have h' : σ.symm i ≠ j := fun he => h (σ.symm_apply_eq.mp he)
    simp [Function.comp_apply, Function.update_of_ne h, Function.update_of_ne h']

end
end D5.S3.Analytic.Fourier.CauchyCompound.CoordinateAction
