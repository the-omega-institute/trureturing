/- GID: D5/S3/Analytic/Fourier/CauchyCompound/FullLabelBlock
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/FullLabelBlock
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Conjugacy of the full-label compound block with the scalar residual. -/

import D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The full-label block of the continued Cauchy compound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks

open MeasureTheory Finset ContinuousLinearMap
open CauchyCompound.CoordinateAction CauchyCompound.Exterior
open CauchyCompound.ProductAction CauchyCompoundOperator

noncomputable section

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [DecidableEq κ]
variable {μ : Measure α} [IsFiniteMeasure μ] {k : ℕ}

private def factors (a : Fin k ≃ Option κ) (v : κ → Scalar μ) (x : Scalar μ) :
    Fin k → Scalar μ :=
  fun i => (a i).elim x v

omit [DecidableEq κ] in
private theorem insert_ae (a : Fin k ≃ Option κ) (v : κ → Scalar μ) (x : Scalar μ) :
    ∀ᵐ z ∂productMeasure (Fin k) μ, pure (factors a v x) z =
      x (z (a.symm none)) * ∏ i, v i (z (a.symm (some i))) := by
  filter_upwards [pure_ae (factors a v x)] with z hz
  rw [hz, ← a.symm.prod_comp, Fintype.prod_option]
  simp [factors]

private theorem norm_pure (f : Fin k → Scalar μ) : ‖pure f‖ = ∏ i, ‖f i‖ := by
  have h : ‖pure f‖ ^ 2 = (∏ i, ‖f i‖) ^ 2 := by
    rw [norm_sq_eq_integral, ← Finset.prod_pow]
    simp_rw [norm_sq_eq_integral]
    calc
      _ = ∫ z, ∏ i, ‖f i (z i)‖ ^ 2 ∂productMeasure (Fin k) μ := by
        apply integral_congr_ae
        filter_upwards [pure_ae f] with z hz
        rw [hz, norm_prod, ← Finset.prod_pow]
      _ = _ := integral_fintype_prod_eq_prod (fun i t => ‖f i t‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg (f i))).mp h

omit [DecidableEq κ] in
private theorem norm_insert (a : Fin k ≃ Option κ) (v : κ → Scalar μ) (x : Scalar μ) :
    ‖pure (factors a v x)‖ = (∏ i, ‖v i‖) * ‖x‖ := by
  rw [norm_pure, ← a.symm.prod_comp, Fintype.prod_option]
  simp [factors, mul_comm]

private def insert (a : Fin k ≃ Option κ) (v : κ → Scalar μ) :
    Scalar μ →L[ℂ] Cube k μ :=
  LinearMap.mkContinuous
    { toFun := fun x => pure (factors a v x)
      map_add' := fun x y => by
        apply Lp.ext
        filter_upwards [insert_ae a v (x + y), insert_ae a v x, insert_ae a v y,
          Lp.coeFn_add (pure (factors a v x)) (pure (factors a v y)),
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) (a.symm none)).ae
            (Lp.coeFn_add x y)] with z hxy hx hy hsum hadd
        rw [hxy, hsum, Pi.add_apply, hx, hy, hadd, Pi.add_apply, add_mul]
      map_smul' := fun c x => by
        apply Lp.ext
        filter_upwards [insert_ae a v (c • x), insert_ae a v x,
          Lp.coeFn_smul c (pure (factors a v x)),
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) (a.symm none)).ae
            (Lp.coeFn_smul c x)] with z hcx hx hsmul hslot
        change pure (factors a v (c • x)) z = (c • pure (factors a v x)) z
        rw [hcx, hsmul, Pi.smul_apply, hx, hslot, Pi.smul_apply, smul_mul_assoc] }
    (∏ i, ‖v i‖) fun x => (norm_insert a v x).le

section Reference

variable (v : κ → Scalar μ) (ℓ : κ → Scalar μ →L[ℂ] ℂ)
variable (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0)

local notation "P" => ScalarSplit.ofBiorthogonal v ℓ h
local notation "𝓕" => LinearMap.range
  (ContinuousLinearMap.toLinearMap (ScalarSplit.projection (ScalarSplit.ofBiorthogonal v ℓ h) none))

private theorem reference_idem (a : Fin k → Option κ) :
    IsIdempotentElem (assignmentProjection P a) := by
  simpa [IsIdempotentElem] using assignmentProjection_mul P a a

omit [IsFiniteMeasure μ] in
private theorem residual_idem : IsIdempotentElem ((P).projection none) := by
  simpa [IsIdempotentElem] using (P).mul_projection none none

private theorem insert_reference_fixed (a : Fin k ≃ Option κ) (x : 𝓕) :
    assignmentProjection P a (insert a v x) = insert a v x := by
  change assignmentProjection P a (pure (factors a v x)) = pure (factors a v x)
  rw [assignmentProjection_pure]
  congr 1
  funext i
  unfold factors
  cases ha : a i with
  | none =>
    change (P).projection none x = x.val
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact congrArg (fun B : End (Scalar μ) => B y) (residual_idem v ℓ h)
  | some j =>
    change ℓ j (v j) • v j = v j
    simp [h]

private theorem reference_range (a : Fin k ≃ Option κ) :
    Set.range (insert a v ∘ (Subtype.val : 𝓕 → Scalar μ)) =
      Set.range (assignmentProjection P a) := by
  let J := (insert a v).comp (𝓕).subtypeL
  have hnorm (x : 𝓕) : ‖J x‖ = (∏ i, ‖v i‖) * ‖x‖ := norm_insert a v x
  have hpos : 0 < ∏ i, ‖v i‖ := by
    apply Finset.prod_pos
    intro i _
    apply norm_pos_iff.mpr
    intro hi
    have he := h i i
    simp [hi] at he
  have ha : AntilipschitzWith (⟨(∏ i, ‖v i‖)⁻¹, inv_nonneg.mpr hpos.le⟩ : NNReal) J := by
    apply J.antilipschitz_of_bound
    intro x
    change ‖x‖ ≤ (∏ i, ‖v i‖)⁻¹ * ‖J x‖
    rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  let : CompleteSpace 𝓕 := (residual_idem v ℓ h).isClosed_range.completeSpace_coe
  have hclosed : IsClosed (LinearMap.range J.toLinearMap : Set (Cube k μ)) :=
    (ha.isComplete_range J.uniformContinuous).isClosed
  change Set.range J = Set.range (assignmentProjection P a)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨J x, insert_reference_fixed v ℓ h a x⟩
  · intro z hz
    obtain ⟨w, rfl⟩ := hz
    have hd := CoordinateAction.denseSpan_pure (ι := Fin k) (μ := μ)
    suffices htop : (LinearMap.range J.toLinearMap).comap
        (assignmentProjection P a).toLinearMap = ⊤ by
      have hw : w ∈ (LinearMap.range J.toLinearMap).comap
        (assignmentProjection P a).toLinearMap := htop ▸ Submodule.mem_top
      exact hw
    apply top_unique
    have hin : Submodule.span ℂ (Set.range (pure (ι := Fin k) (μ := μ))) ≤
        (LinearMap.range J.toLinearMap).comap (assignmentProjection P a).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f, rfl⟩
      let x : 𝓕 := ⟨(P).projection none (f (a.symm none)), ⟨_, rfl⟩⟩
      let c (i : Option κ) := i.elim 1 fun j => ℓ j (f (a.symm (some j)))
      refine ⟨(∏ i, c (a i)) • x, ?_⟩
      change J ((∏ i, c (a i)) • x) = assignmentProjection P a (pure f)
      rw [map_smul, assignmentProjection_pure]
      change (∏ i, c (a i)) • pure (factors a v x) = _
      rw [← pure_smul_factors]
      congr 1
      funext i
      cases hi : a i with
      | none =>
        have e : a.symm none = i := by rw [← hi, a.symm_apply_apply]
        simp [c, factors, hi, x, e]
      | some j =>
        have e : a.symm (some j) = i := by rw [← hi, a.symm_apply_apply]
        simp [c, factors, hi, e]
        rfl
    have hpre : IsClosed ((LinearMap.range J.toLinearMap).comap
        (assignmentProjection P a).toLinearMap : Set (Cube k μ)) :=
      hclosed.preimage (assignmentProjection P a).continuous
    intro z _
    exact hpre.closure_subset_iff.mpr hin (hd z)

private theorem permuteLp_mul (σ τ : Equiv.Perm (Fin k)) (f : Cube k μ) :
    permuteLp σ (permuteLp τ f) = permuteLp (σ * τ) f := by
  suffices (permuteLp σ).toContinuousLinearMap.comp (permuteLp τ).toContinuousLinearMap =
      (permuteLp (μ := μ) (σ * τ)).toContinuousLinearMap from
    congrArg (fun A : End (Cube k μ) => A f) this
  apply eq_of_pure
  intro g
  change permuteLp σ (permuteLp τ (pure g)) = permuteLp (σ * τ) (pure g)
  rw [permuteLp_pure, permuteLp_pure, permuteLp_pure]
  rfl

private theorem sign_mul (σ τ : Equiv.Perm (Fin k)) :
    permSign (σ * τ) = permSign σ * permSign τ := by
  simp [permSign, Equiv.Perm.sign_mul]

private theorem sign_square (σ : Equiv.Perm (Fin k)) :
    permSign σ * permSign σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSign, h]

private def signedSum : End (Cube k μ) :=
  ∑ σ : Equiv.Perm (Fin k), permSign σ • (permuteLp σ).toContinuousLinearMap

private theorem signedSum_apply (f : Cube k μ) :
    signedSum f = ∑ σ : Equiv.Perm (Fin k), permSign σ • permuteLp σ f := by
  simp [signedSum, _root_.sum_apply]

private theorem signedSum_mem (f : Cube k μ) : signedSum f ∈ antisymmetric k μ := by
  intro τ
  rw [signedSum_apply, map_sum, Finset.smul_sum]
  simp only [map_smul, permuteLp_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  change permSign σ • permuteLp (τ * σ) f = permSign τ • (permSign (τ * σ) • _)
  rw [sign_mul, smul_smul, ← mul_assoc, sign_square, one_mul]
  rfl

private theorem signature_equiv (a : Fin k ≃ Option κ) :
    signature a = (univ, 1) := by
  apply Prod.ext
  · ext l
    simp [signature, a.surjective (some l)]
  · change ((univ : Finset (Fin k)).filter (fun i => a i = none)).card = 1
    rw [Finset.card_eq_one]
    refine ⟨a.symm none, ?_⟩
    ext i
    simp [a.eq_symm_apply]

private theorem full_assignments (a : Fin k ≃ Option κ) :
    ∃ e : Equiv.Perm (Fin k) ≃ {b : Fin k → Option κ // b ∈ univ.filter
        (fun b => signature b = (univ, 1))}, ∀ σ, (e σ).val = a ∘ σ.symm := by
  let rep (σ : Equiv.Perm (Fin k)) :
      {b : Fin k → Option κ // b ∈ univ.filter (fun b => signature b = (univ, 1))} :=
    ⟨a ∘ σ.symm, mem_filter.mpr ⟨mem_univ _, signature_equiv (σ.symm.trans a)⟩⟩
  have hinj : Function.Injective rep := by
    intro σ τ he
    suffices hh : σ.symm = τ.symm from by simpa only [Equiv.symm_symm] using congrArg Equiv.symm hh
    apply Equiv.ext
    intro i
    exact a.injective (congrFun (congrArg Subtype.val he) i)
  have hsurj : Function.Surjective rep := by
    intro b
    have hb := (mem_filter.mp b.property).2
    have hsur : Function.Surjective b.val := by
      intro l
      cases l with
      | none =>
        have hcard : ((univ : Finset (Fin k)).filter (fun i => b.val i = none)).card = 1 :=
          congrArg Prod.snd hb
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
        exact ⟨i, (mem_filter.mp hi).2⟩
      | some l =>
        have hl : l ∈ (signature b.val).1 := by rw [hb]; simp
        simpa [signature] using hl
    let e : Fin k ≃ Option κ := Equiv.ofBijective b.val
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsur, Fintype.card_congr a⟩)
    refine ⟨(e.trans a.symm).symm, Subtype.ext (funext fun i => ?_)⟩
    exact a.apply_symm_apply (e i)
  exact ⟨Equiv.ofBijective rep ⟨hinj, hsurj⟩, fun _ => rfl⟩

private theorem reconstruct (a : Fin k ≃ Option κ) (f : Cube k μ)
    (hf : f ∈ antisymmetric k μ) :
    signedSum (assignmentProjection P a f) = blockProjection P (univ, 1) f := by
  obtain ⟨e, he⟩ := full_assignments a
  rw [signedSum_apply, blockProjection, _root_.sum_apply,
    ← Finset.sum_coe_sort (s := (univ : Finset (Fin k → Option κ)).filter
      (fun b => signature b = (univ, 1)))]
  refine Fintype.sum_equiv e
    (fun σ => permSign σ • permuteLp σ (assignmentProjection P a f))
    (fun b => assignmentProjection P b.val f) fun σ => ?_
  have hc := congrArg (fun B : End (Cube k μ) => B f) (permute_assignment P σ a)
  change permuteLp σ (assignmentProjection P a f) =
    assignmentProjection P (a ∘ σ.symm) (permuteLp σ f) at hc
  rw [he, hc, hf σ, map_smul, smul_smul, sign_square, one_smul]

private theorem recover_reference (a : Fin k ≃ Option κ) (f : Cube k μ)
    (hf : assignmentProjection P a f = f) :
    assignmentProjection P a (signedSum f) = f := by
  rw [signedSum_apply, map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · have h1 : permuteLp (1 : Equiv.Perm (Fin k)) f = f := by
      suffices (permuteLp (1 : Equiv.Perm (Fin k))).toContinuousLinearMap =
          (1 : End (Cube k μ)) from congrArg (fun B : End (Cube k μ) => B f) this
      apply eq_of_pure
      intro g
      change permuteLp 1 (pure g) = pure g
      rw [permuteLp_pure]
      rfl
    simp [h1, permSign, hf]
  · intro σ _ hσ
    let b := a ∘ σ
    have hb : b ≠ (a : Fin k → Option κ) := by
      intro he
      apply hσ
      apply Equiv.ext
      intro i
      exact a.injective (congrFun he i)
    have hc := congrArg (fun B : End (Cube k μ) => B f) (permute_assignment P σ b)
    have hba : b ∘ σ.symm = a := by ext i; simp [b]
    rw [hba] at hc
    change permuteLp σ (assignmentProjection P b f) =
      assignmentProjection P a (permuteLp σ f) at hc
    have hz : assignmentProjection P b f = 0 := by
      have hh := assignmentProjection_mul P b a
      rw [ite_eq_right hb] at hh
      have hh' := congrArg (fun B : End (Cube k μ) => B f) hh
      simpa only [mul_apply_eq_comp, hf, zero_apply] using hh'
    simp [← hc, hz]
  · simp

omit [DecidableEq κ] in
private theorem act_signedSum_insert (a : Fin k ≃ Option κ) (T : End (Scalar μ))
    (d : κ → ℂ) (hv : ∀ i, T (v i) = d i • v i) (x : Scalar μ) :
    actOn (univ : Finset (Fin k)) (fun _ => T) (signedSum (insert a v x)) =
      (∏ i, d i) • signedSum (insert a v (T x)) := by
  rw [signedSum_apply, signedSum_apply]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm (∏ i, d i)]
  congr 1
  change actOn univ (fun _ => T) (permuteLp σ (pure (factors a v x))) =
    (∏ i, d i) • permuteLp σ (pure (factors a v (T x)))
  rw [permuteLp_pure, permuteLp_pure, actOn_pure]
  let c (i : Option κ) := i.elim 1 d
  have hc : (∏ i, c (a (σ.symm i))) = ∏ i, d i := by
    change (∏ i, c ((σ.symm.trans a) i)) = _
    rw [(σ.symm.trans a).prod_comp c, Fintype.prod_option]
    simp [c]
  rw [← hc, ← pure_smul_factors]
  congr 1
  funext i
  simp only [mem_univ, ite_true, Function.comp_apply, factors]
  cases hi : a (σ.symm i) with
  | none => simp [c]
  | some j => simp [c, hv]

end Reference

/-- For a biorthogonal family of matching scalar eigenvectors and eigenfunctionals, the
ordered-chamber block containing each selected line once and one residual slot is
continuously isomorphic to the scalar residual. In these coordinates the compound acts
as the scalar residual operator times the product of the selected eigenvalues. -/
theorem continuedCauchyCompoundOp_fullLabelBlock {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Set.Icc (-N) N) (v : κ → Scalar (intervalMeasure m))
    (ℓ : κ → Scalar (intervalMeasure m) →L[ℂ] ℂ)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) (d : κ → ℂ)
    (hv : ∀ i, continuedCauchyScalarOp hN hm hb (v i) = d i • v i)
    (hℓ : ∀ i x, ℓ i (continuedCauchyScalarOp hN hm hb x) = d i * ℓ i x) :
    let k := Fintype.card κ + 1
    let F := ((ScalarSplit.ofBiorthogonal v ℓ h).projection none).range
    let B := chamberBlock (k := k) (ScalarSplit.ofBiorthogonal v ℓ h) (univ, 1)
    ∃ (e : F ≃L[ℂ] B.range) (R : End F),
      (∀ x : F, (R x : Scalar (intervalMeasure m)) = continuedCauchyScalarOp hN hm hb x) ∧
      ∀ x : F, continuedCauchyCompoundOp k hN hm hb (e x).val =
        (∏ i, d i) • (e (R x)).val := by
  let k := Fintype.card κ + 1
  let a : Fin k ≃ Option κ := Fintype.equivOfCardEq (by simp [k])
  let T := continuedCauchyScalarOp hN hm hb
  let split := ScalarSplit.ofBiorthogonal v ℓ h
  let F := (split.projection none).range
  let B := chamberBlock (k := k) split (univ, 1)
  let C := chamberAntisymmetricEquiv k m
  let A := continuedCauchyCompoundOp k hN hm hb
  change ∃ (e : F ≃L[ℂ] B.range) (R : End F), (∀ x : F, (R x).val = T x) ∧
    ∀ x : F, A (e x).val = (∏ i, d i) • (e (R x)).val
  have hT := ScalarSplit.ofBiorthogonal_commute v ℓ h T d hv hℓ
  have hblocks := continuedCauchyCompoundOp_blocks (k := k) hN hm hb split hT
  have hB : IsIdempotentElem B := by
    simpa [B, IsIdempotentElem] using hblocks.2.1 (univ, 1) (univ, 1)
  let : CompleteSpace F := (residual_idem v ℓ h).isClosed_range.completeSpace_coe
  let : CompleteSpace B.range := (hblocks.2.2.2 (univ, 1)).completeSpace_coe
  let R : End F := T.restrict fun x hx =>
    (ScalarSplit.mem_residual_iff v ℓ h _).mpr fun i => by
      rw [hℓ, (ScalarSplit.mem_residual_iff v ℓ h _).mp hx i, mul_zero]
  let J : F →L[ℂ] Cube k (intervalMeasure m) :=
    signedSum.comp ((insert a v).comp F.subtypeL)
  let Janti := J.codRestrict (antisymmetricCube k m) fun x => by
    rw [← antisymmetric_eq_antisymmetricCube]
    exact signedSum_mem _
  let Jch := C.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Janti
  have hJ (x : F) : (C (Jch x)).val = signedSum (insert a v x) :=
    congrArg Subtype.val (C.apply_symm_apply (Janti x))
  have hJmem (x : F) : Jch x ∈ B.range := by
    refine ⟨Jch x, ?_⟩
    apply C.injective
    apply Subtype.ext
    change (C (chamberBlock split (univ, 1) (Jch x))).val = (C (Jch x)).val
    rw [chamberBlock_apply, hJ]
    have hs := signedSum_mem (insert a v x)
    rw [← reconstruct v ℓ h a _ hs, recover_reference v ℓ h a _
      (insert_reference_fixed v ℓ h a x)]
  let E := Jch.codRestrict B.range hJmem
  have hEinj : Function.Injective E := by
    intro x y he
    have hh := congrArg (fun z : B.range => (C z.val).val) he
    change (C (Jch x)).val = (C (Jch y)).val at hh
    rw [hJ, hJ] at hh
    have hx := recover_reference v ℓ h a _ (insert_reference_fixed v ℓ h a x)
    have hy := recover_reference v ℓ h a _ (insert_reference_fixed v ℓ h a y)
    have hxy : insert a v x = insert a v y := hx.symm.trans
      ((congrArg (assignmentProjection split a) hh).trans hy)
    have hz : insert a v ((x : Scalar (intervalMeasure m)) - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hn := norm_insert a v ((x : Scalar (intervalMeasure m)) - y)
    change ‖insert a v ((x : Scalar (intervalMeasure m)) - y)‖ = _ at hn
    rw [hz, norm_zero, eq_comm, mul_eq_zero] at hn
    have hnonzero : ∏ i, ‖v i‖ ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      intro hi
      have he := h i i
      rw [norm_eq_zero.mp hi, map_zero, ite_eq_left rfl] at he
      exact zero_ne_one he
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (hn.resolve_left hnonzero)))
  have hEsurj : Function.Surjective E := by
    intro y
    let f : Cube k (intervalMeasure m) := (C y.val).val
    have hf : f ∈ antisymmetric k (intervalMeasure m) := by
      rw [antisymmetric_eq_antisymmetricCube]
      exact (C y.val).property
    have hy : B y.val = y.val := by
      obtain ⟨u, hu⟩ := y.property
      change B u = y.val at hu
      rw [← hu]
      exact congrArg (fun D : End _ => D u) hB
    have href : assignmentProjection split a f ∈ Set.range (assignmentProjection split a) :=
      ⟨f, rfl⟩
    have hr := reference_range v ℓ h a
    obtain ⟨x, hx⟩ := hr.symm ▸ href
    change insert a v x = assignmentProjection split a f at hx
    refine ⟨x, Subtype.ext (C.injective (Subtype.ext ?_))⟩
    change (C (Jch x)).val = f
    rw [hJ, hx, reconstruct v ℓ h a f hf]
    exact (chamberBlock_apply split (univ, 1) y.val).symm.trans
      (congrArg (fun z => (C z).val) hy)
  let e := ContinuousLinearEquiv.ofBijective E (LinearMap.ker_eq_bot.mpr hEinj)
    (LinearMap.range_eq_top.mpr hEsurj)
  refine ⟨e, R, fun _ => rfl, fun x => ?_⟩
  change A (Jch x) = (∏ i, d i) • Jch (R x)
  apply C.injective
  apply Subtype.ext
  change (C (continuedCauchyCompoundOp k hN hm hb (Jch x))).val =
    (C ((∏ i, d i) • Jch (R x))).val
  rw [← continuedCauchyProductOp_intertwines hN hm hb, continuedCauchyProductOp_eq_actOn]
  rw [map_smul, Submodule.coe_smul, hJ, hJ]
  exact act_signedSum_insert v a T d hv x

end
end D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks
