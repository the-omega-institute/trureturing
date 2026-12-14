/- GID: D5/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/SpectralBlocks
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Finite invariant projection blocks on the antisymmetric product cube. -/

import D5.S3.Analytic.Fourier.CauchyCompound.ProductAction
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-! # Scalar projection blocks on antisymmetric product L² -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks

open MeasureTheory Finset ContinuousLinearMap
open CauchyCompound.CoordinateAction CauchyCompound.Exterior

noncomputable section

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [DecidableEq κ]
variable {μ : Measure α} [IsFiniteMeasure μ] {k : ℕ}

abbrev Scalar (μ : Measure α) := Lp ℂ 2 μ
abbrev Cube (k : ℕ) (μ : Measure α) := Lp ℂ 2 (productMeasure (Fin k) μ)
abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

/-- The simple labels are the split-off lines. The label `none` is the residual. -/
structure ScalarSplit (κ : Type*) [Fintype κ] [DecidableEq κ] (μ : Measure α) where
  projection : Option κ → End (Scalar μ)
  mul_projection : ∀ a b, projection a * projection b =
    if a = b then projection a else 0
  sum_projection : ∑ a, projection a = 1
  line : ∀ a : κ, ∃ v : Scalar μ, ∀ x : Scalar μ, ∃ c : ℂ, projection (some a) x = c • v

/-- The product projection for a specified assignment of labels to slots. -/
def assignmentProjection (P : ScalarSplit κ μ) (a : Fin k → Option κ) : End (Cube k μ) :=
  actOn univ (P.projection ∘ a)

theorem assignmentProjection_pure (P : ScalarSplit κ μ) (a : Fin k → Option κ)
    (f : Fin k → Scalar μ) :
    assignmentProjection P a (pure f) = pure (fun i => P.projection (a i) (f i)) := by
  simp [assignmentProjection, actOn_pure]

private theorem pure_eq_zero_of_slot {f : Fin k → Scalar μ} (i : Fin k) (h : f i = 0) :
    pure f = 0 := by
  apply Lp.ext
  have hz : ∀ᵐ t ∂μ, f i t = 0 := by
    rw [h]
    exact Lp.coeFn_zero ℂ 2 μ
  filter_upwards [pure_ae f, Lp.coeFn_zero ℂ 2 (productMeasure (Fin k) μ),
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) i).ae hz] with x hx hzero hi
  rw [hx, hzero]
  exact Finset.prod_eq_zero (mem_univ i) hi

/-- Assignment projections multiply by retaining an assignment exactly when both labels agree in
every slot. -/
theorem assignmentProjection_mul (P : ScalarSplit κ μ) (a b : Fin k → Option κ) :
    assignmentProjection P a * assignmentProjection P b =
      if a = b then assignmentProjection P a else 0 := by
  apply eq_of_pure
  intro f
  simp only [mul_apply_eq_comp, assignmentProjection_pure]
  by_cases h : a = b
  · subst b
    simp only [ite_true, assignmentProjection_pure]
    congr 1
    funext i
    have hi := congrArg (fun A : End (Scalar μ) => A (f i)) (P.mul_projection (a i) (a i))
    simpa [mul_apply_eq_comp] using hi
  · rw [ite_eq_right h, zero_apply]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply pure_eq_zero_of_slot i
    have hh := congrArg (fun A : End (Scalar μ) => A (f i)) (P.mul_projection (a i) (b i))
    simpa [mul_apply_eq_comp, hi] using hh

/-- Summing the assignment projections recovers the identity on the full product space. -/
theorem sum_assignmentProjection (P : ScalarSplit κ μ) :
    ∑ a : Fin k → Option κ, assignmentProjection P a = (1 : End (Cube k μ)) := by
  apply eq_of_pure
  intro f
  simp only [_root_.sum_apply, one_apply_eq_self, assignmentProjection_pure]
  apply Lp.ext
  have hf : ∀ i, (∑ a : Option κ, P.projection a (f i)) = f i := by
    intro i
    have h := congrArg (fun A : End (Scalar μ) => A (f i)) P.sum_projection
    simpa using h
  have hscalar (i : Fin k) : ∀ᵐ t ∂μ, ∑ a : Option κ, P.projection a (f i) t = f i t := by
    have h := Lp.coeFn_fun_finsetSum univ (fun a : Option κ => P.projection a (f i))
    rw [hf i] at h
    exact h.symm
  filter_upwards [Lp.coeFn_fun_finsetSum (s := (univ : Finset (Fin k → Option κ)))
    (fun a => pure (fun i => P.projection (a i) (f i))),
    ae_all_iff.mpr (fun a : Fin k → Option κ => pure_ae (fun i => P.projection (a i) (f i))),
    ae_all_iff.mpr (fun i : Fin k =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => μ) i).ae (hscalar i)),
    pure_ae f] with x hsum hproducts hcoords hfx
  rw [hsum, hfx]
  calc
    _ = ∑ a : Fin k → Option κ, ∏ i, P.projection (a i) (f i) (x i) :=
      Finset.sum_congr rfl fun a _ => hproducts a
    _ = ∏ i, ∑ a : Option κ, P.projection a (f i) (x i) := (Fintype.prod_sum (fun (i : Fin k) (a : Option κ) => P.projection a (f i) (x i))).symm
    _ = _ := Finset.prod_congr rfl fun i _ => hcoords i

theorem permute_assignment (P : ScalarSplit κ μ) (σ : Equiv.Perm (Fin k))
    (a : Fin k → Option κ) :
    (permuteLp σ).toContinuousLinearMap * assignmentProjection P a =
      assignmentProjection P (a ∘ σ.symm) * (permuteLp σ).toContinuousLinearMap := by
  apply eq_of_pure
  intro f
  change permuteLp σ (assignmentProjection P a (pure f)) =
    assignmentProjection P (a ∘ σ.symm) (permuteLp σ (pure f))
  rw [assignmentProjection_pure, permuteLp_pure, permuteLp_pure, assignmentProjection_pure]
  rfl

/-- The block label records the included simple lines and the number of residual slots. -/
def signature (a : Fin k → Option κ) : Finset κ × ℕ :=
  (univ.filter fun l => ∃ i, a i = some l, (univ.filter fun i => a i = none).card)

private theorem signature_permute (σ : Equiv.Perm (Fin k)) (a : Fin k → Option κ) :
    signature (a ∘ σ.symm) = signature a := by
  apply Prod.ext
  · ext l
    simp only [signature, mem_filter, mem_univ, true_and, Function.comp_apply]
    exact (σ.symm.surjective.exists (p := fun i => a i = some l)).symm
  · change (univ.filter fun i => (a ∘ σ.symm) i = none).card =
      (univ.filter fun i => a i = none).card
    apply Finset.card_bij (fun i _ => σ.symm i)
    · simp
    · exact fun _ _ _ _ h => σ.symm.injective h
    · intro i hi
      exact ⟨σ i, by simpa [Function.comp_def] using hi, σ.symm_apply_apply i⟩

/-- Sum over all assignments of a given signature. -/
def blockProjection (P : ScalarSplit κ μ) (s : Finset κ × ℕ) : End (Cube k μ) :=
  ∑ a ∈ univ.filter (fun a => signature a = s), assignmentProjection P a

private theorem permute_block (P : ScalarSplit κ μ) (s : Finset κ × ℕ)
    (σ : Equiv.Perm (Fin k)) :
    Commute (permuteLp σ).toContinuousLinearMap (blockProjection P s) := by
  classical
  change (permuteLp σ).toContinuousLinearMap * blockProjection P s =
    blockProjection P s * (permuteLp σ).toContinuousLinearMap
  simp only [blockProjection, Finset.mul_sum, Finset.sum_mul, permute_assignment]
  refine Finset.sum_bij' (fun a _ => a ∘ σ.symm) (fun a _ => a ∘ σ)
    (fun a ha => by simpa [signature_permute] using ha)
    (fun a ha => mem_filter.mpr ⟨mem_univ _, (signature_permute σ.symm a).trans
      (mem_filter.mp ha).2⟩)
    (fun a _ => by ext i; simp)
    (fun a _ => by ext i; simp) (fun _ _ => rfl)

/-- The signed permutation eigenspace of the product action. -/
def antisymmetric (k : ℕ) (μ : Measure α) [IsFiniteMeasure μ] : Submodule ℂ (Cube k μ) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin k), permuteLp σ f = permSign σ • f}
  zero_mem' σ := by simp
  add_mem' hf hg σ := by simp only [map_add, smul_add, hf σ, hg σ]
  smul_mem' c f hf σ := by rw [map_smul, hf σ, smul_comm]

/-- Antisymmetry is a closed condition in the product L² norm. -/
theorem isClosed_antisymmetric : IsClosed (antisymmetric k μ : Set (Cube k μ)) := by
  change IsClosed {f : Cube k μ | ∀ σ : Equiv.Perm (Fin k), permuteLp σ f = permSign σ • f}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun σ : Equiv.Perm (Fin k) =>
    isClosed_eq (permuteLp (μ := μ) σ).continuous ((continuous_id : Continuous (id : Cube k μ → Cube k μ)).const_smul (permSign σ))

/-- Grouped projections preserve the signed eigenspace. -/
theorem blockProjection_mem (P : ScalarSplit κ μ) (s : Finset κ × ℕ) {f : Cube k μ}
    (hf : f ∈ antisymmetric k μ) : blockProjection P s f ∈ antisymmetric k μ := by
  intro σ
  have h := congrArg (fun A : End (Cube k μ) => A f) (permute_block P s σ).eq
  change permuteLp σ (blockProjection P s f) = blockProjection P s (permuteLp σ f) at h
  rw [h, hf σ, map_smul]

theorem pure_smul_factors (c : Fin k → ℂ) (f : Fin k → Scalar μ) :
    pure (fun i => c i • f i) = (∏ i, c i) • pure f := by
  apply Lp.ext
  refine (pure_ae _).trans ?_
  filter_upwards [ae_eval_prod (fun i => Lp.coeFn_smul (c i) (f i)),
    Lp.coeFn_smul (∏ i, c i) (pure f), pure_ae f] with x hx hsmul hf
  rw [hx, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, hf]

private theorem swap_assignment_fixed (P : ScalarSplit κ μ) (a : Fin k → Option κ)
    {i j : Fin k} {l : κ} (hi : a i = some l) (hj : a j = some l) :
    (permuteLp (Equiv.swap i j)).toContinuousLinearMap * assignmentProjection P a =
      assignmentProjection P a := by
  apply eq_of_pure
  intro f
  change permuteLp (Equiv.swap i j) (assignmentProjection P a (pure f)) =
    assignmentProjection P a (pure f)
  rw [assignmentProjection_pure]
  obtain ⟨v, hv⟩ := P.line l
  obtain ⟨ci, hci⟩ := hv (f i)
  obtain ⟨cj, hcj⟩ := hv (f j)
  let g (u : Fin k) := if u = i ∨ u = j then v else P.projection (a u) (f u)
  let c (u : Fin k) := if u = i then ci else if u = j then cj else 1
  have hg : (fun u => P.projection (a u) (f u)) = fun u => c u • g u := by
    funext u
    by_cases hui : u = i
    · subst u
      simpa [c, g, hi] using hci
    · by_cases huj : u = j
      · subst u
        simpa [c, g, hui, hj] using hcj
      · simp [c, g, hui, huj]
  have hswap : g ∘ (Equiv.swap i j).symm = g := by
    funext u
    by_cases hui : u = i
    · subst u
      simp [g]
    · by_cases huj : u = j
      · subst u
        simp [g]
      · simp [g, hui, huj, Equiv.swap_apply_of_ne_of_ne]
  rw [hg, pure_smul_factors, map_smul, permuteLp_pure, hswap]

/-- An assignment repeating a simple line vanishes on antisymmetric vectors. -/
theorem assignmentProjection_eq_zero_of_repeat (P : ScalarSplit κ μ)
    (a : Fin k → Option κ) {i j : Fin k} {l : κ} (hij : i ≠ j)
    (hi : a i = some l) (hj : a j = some l) {f : Cube k μ} (hf : f ∈ antisymmetric k μ) :
    assignmentProjection P a f = 0 := by
  let σ := Equiv.swap i j
  have ha : a ∘ σ.symm = a := by
    funext u
    by_cases hui : u = i
    · subst u
      simpa [σ] using hj.trans hi.symm
    · by_cases huj : u = j
      · subst u
        simpa [σ] using hi.trans hj.symm
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hui huj]
  have he := congrArg (fun A : End (Cube k μ) => A f)
    ((swap_assignment_fixed P a hi hj).symm.trans ((permute_assignment P σ a).trans
      (by rw [ha])))
  change assignmentProjection P a f = assignmentProjection P a (permuteLp σ f) at he
  have hs : permSign σ = -1 := by simp [σ, permSign, Equiv.Perm.sign_swap hij]
  rw [hf σ, hs, map_smul, neg_one_smul] at he
  have htwo : (2 : ℂ) • assignmentProjection P a f = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Two grouped projections multiply to their common projection or to zero. -/
theorem blockProjection_mul (P : ScalarSplit κ μ) (s t : Finset κ × ℕ) :
    (blockProjection (k := k) P s) * blockProjection P t =
      if s = t then blockProjection P s else 0 := by
  classical
  simp only [blockProjection, Finset.sum_mul, Finset.mul_sum, assignmentProjection_mul]
  by_cases hst : s = t
  · subst t
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · exact fun h => (h ha).elim
  · rw [ite_eq_right hst]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    have hab : a ≠ b := by
      intro h
      subst b
      exact hst ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
    simp [Ne.symm hab]

/-- Only signatures realized by an assignment need to be indexed. -/
def signatures (k : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] : Finset (Finset κ × ℕ) :=
  univ.image (signature (k := k) (κ := κ))

/-- The grouped projections sum to the identity. Together with their multiplication law this
gives a finite direct sum on the signed sector. -/
theorem sum_blockProjection (P : ScalarSplit κ μ) :
    ∑ s ∈ signatures k κ, blockProjection P s = (1 : End (Cube k μ)) := by
  rw [← sum_assignmentProjection P]
  exact Finset.sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem _ ha) _

/-- The uniform coordinate action commutes with every block when the scalar operator commutes
with the scalar projections. -/
theorem blockProjection_commute (P : ScalarSplit κ μ) (T : End (Scalar μ))
    (hT : ∀ a, Commute T (P.projection a)) (s : Finset κ × ℕ) :
    Commute (actOn (univ : Finset (Fin k)) fun _ => T) (blockProjection P s) := by
  have h (a : Fin k → Option κ) :
      Commute (actOn univ fun _ : Fin k => T) (assignmentProjection P a) := by
    apply eq_of_pure
    intro f
    simp only [mul_apply_eq_comp, assignmentProjection_pure,
      actOn_pure, mem_univ, ite_true]
    congr 1
    funext i
    exact congrArg (fun A : End (Scalar μ) => A (f i)) (hT (a i)).eq
  change _ * blockProjection P s = blockProjection P s * _
  simp only [blockProjection, Finset.mul_sum, Finset.sum_mul, (h _).eq]

/-- The signed sector used by the chamber isometry is the permutation eigenspace for the
actual interval measure. -/
theorem antisymmetric_eq_antisymmetricCube (k : ℕ) (m : ℝ) :
    antisymmetric k (ProductAction.intervalMeasure m) = antisymmetricCube k m := by
  ext f
  constructor
  · intro h σ
    have he := Lp.coeFn_compMeasurePreserving f (permute_cubeMeasure m σ)
    change (fun x => (permuteLp σ.symm f) x) =ᵐ[cubeMeasure k m] (fun x => f (permute σ x))
      at he
    have hs : permSign σ.symm = permSign σ := by
      simp [permSign]
    have hh := h σ.symm
    rw [hs] at hh
    filter_upwards [he, Lp.coeFn_smul (permSign σ) f] with x hx hy
    exact hx.symm.trans ((congrArg (fun F : Cube k (ProductAction.intervalMeasure m) =>
      F x) hh).trans hy)
  · intro h σ
    have he := Lp.coeFn_compMeasurePreserving f (permute_cubeMeasure m σ.symm)
    change (fun x => (permuteLp σ f) x) =ᵐ[cubeMeasure k m] (fun x => f (permute σ.symm x))
      at he
    have hs : permSign σ.symm = permSign σ := by
      simp [permSign]
    apply Lp.ext
    filter_upwards [he, h σ.symm, Lp.coeFn_smul (permSign σ) f] with x hx ht hy
    exact hx.trans (ht.trans ((congrArg (fun z : ℂ => z * f x) hs).trans hy.symm))

/-- A finite biorthogonal family gives rank-one projections and their residual projection. -/
def ScalarSplit.ofBiorthogonal (v : κ → Scalar μ) (ℓ : κ → Scalar μ →L[ℂ] ℂ)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) : ScalarSplit κ μ := by
  let p (i : κ) := (ℓ i).smulRight (v i)
  let S := ∑ i, p i
  have hp (i j : κ) : p i * p j = if i = j then p i else 0 := by
    ext1 x
    change ℓ i (ℓ j x • v j) • v i = _
    rw [map_smul, h]
    split_ifs with hij
    · subst j
      simp [p, smul_eq_mul]
    · simp
  have hl (i : κ) : S * p i = p i := by simp [S, Finset.sum_mul, hp]
  have hr (i : κ) : p i * S = p i := by
    simp [S, Finset.mul_sum, hp, eq_comm (a := i)]
  have hs : S * S = S := by simp [S, Finset.mul_sum, show ∀ i, (∑ j, p j) * p i = p i from hl]
  refine ⟨Option.elim' (1 - S) p, ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b
    · change (1 - S) * (1 - S) = if none = (none : Option κ) then 1 - S else 0
      simp [sub_mul, mul_sub, hs]
    · simp [sub_mul, hl]
    · simp [mul_sub, hr]
    · simpa using hp _ _
  · rw [Fintype.sum_option]
    exact sub_add_cancel 1 S
  · exact fun i => ⟨v i, fun x => ⟨ℓ i x, rfl⟩⟩

omit [IsFiniteMeasure μ] in
/-- The residual range of the biorthogonal split is exactly the joint kernel of the left
eigenfunctionals. -/
theorem ScalarSplit.mem_residual_iff (v : κ → Scalar μ) (ℓ : κ → Scalar μ →L[ℂ] ℂ)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0) (x : Scalar μ) :
    x ∈ ((ofBiorthogonal v ℓ h).projection none).range ↔ ∀ i, ℓ i x = 0 := by
  let Q := (ofBiorthogonal v ℓ h).projection none
  have hQ (y : Scalar μ) : Q y = y - ∑ j, ℓ j y • v j := by
    change ((1 : End (Scalar μ)) - ∑ j, (ℓ j).smulRight (v j)) y = _
    simp only [sub_apply, one_apply_eq_self, _root_.sum_apply, smulRight_apply]
  constructor
  · rintro ⟨y, rfl⟩ i
    change ℓ i (Q y) = 0
    rw [hQ, map_sub, map_sum]
    simp [map_smul, h, smul_eq_mul, eq_comm (a := i)]
  · intro hx
    refine ⟨x, ?_⟩
    change Q x = x
    rw [hQ]
    simp [hx]

omit [IsFiniteMeasure μ] in
/-- Right eigenvectors and left eigenfunctionals with matching eigenvalues make the
biorthogonal split invariant. -/
theorem ScalarSplit.ofBiorthogonal_commute (v : κ → Scalar μ) (ℓ : κ → Scalar μ →L[ℂ] ℂ)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0)
    (T : End (Scalar μ)) (d : κ → ℂ)
    (hv : ∀ i, T (v i) = d i • v i) (hℓ : ∀ i x, ℓ i (T x) = d i * ℓ i x) :
    ∀ a, Commute T ((ofBiorthogonal v ℓ h).projection a) := by
  have hp (i : κ) : Commute T ((ℓ i).smulRight (v i)) := by
    ext1 x
    change T (ℓ i x • v i) = ℓ i (T x) • v i
    rw [map_smul, hv, hℓ, smul_smul, mul_comm (ℓ i x)]
  intro a
  cases a with
  | none =>
    change Commute T (1 - ∑ i, (ℓ i).smulRight (v i))
    exact (Commute.one_right T).sub_right (Commute.sum_right univ _ T fun i _ => hp i)
  | some i => exact hp i

/-- The block projection transported to the ordered chamber by the signed isometry. -/
def chamberBlock {m : ℝ} (P : ScalarSplit κ (ProductAction.intervalMeasure m))
    (s : Finset κ × ℕ) : End (Lp ℂ 2 (CauchyCompoundBounds.compoundMeasure k m)) :=
  let e := (chamberAntisymmetricEquiv k m).toContinuousLinearEquiv
  let B : End (antisymmetricCube k m) := (blockProjection (k := k) P s).restrict
    (p := antisymmetricCube k m) (q := antisymmetricCube k m) (fun f hf => by
      rw [← antisymmetric_eq_antisymmetricCube] at hf ⊢
      exact blockProjection_mem P s hf)
  e.symm.toContinuousLinearMap.comp (B.comp e.toContinuousLinearMap)

theorem chamberBlock_apply {m : ℝ} (P : ScalarSplit κ (ProductAction.intervalMeasure m))
    (s : Finset κ × ℕ) (f : Lp ℂ 2 (CauchyCompoundBounds.compoundMeasure k m)) :
    (chamberAntisymmetricEquiv k m (chamberBlock P s f)).val =
      blockProjection P s (chamberAntisymmetricEquiv k m f).val := by
  unfold chamberBlock
  exact congrArg Subtype.val ((chamberAntisymmetricEquiv k m).apply_symm_apply _)

/-- On the closed parameter interval the chamber compound has a finite resolution of the
identity by commuting, pairwise annihilating block projections. -/
theorem continuedCauchyCompoundOp_blocks {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Set.Icc (-N) N) (P : ScalarSplit κ (ProductAction.intervalMeasure m))
    (hP : ∀ a, Commute (ProductAction.continuedCauchyScalarOp hN hm hb) (P.projection a)) :
    (∑ s ∈ signatures k κ, chamberBlock P s =
      (1 : End (Lp ℂ 2 (CauchyCompoundBounds.compoundMeasure k m)))) ∧
    (∀ s t, (chamberBlock (k := k) P s) * chamberBlock P t =
      if s = t then chamberBlock P s else 0) ∧
    (∀ s, Commute (CauchyCompoundOperator.continuedCauchyCompoundOp k hN hm hb)
      (chamberBlock P s)) ∧
    (∀ s, IsClosed ((chamberBlock (k := k) P s).range :
      Set (Lp ℂ 2 (CauchyCompoundBounds.compoundMeasure k m)))) := by
  have hinj : Function.Injective (fun f => (chamberAntisymmetricEquiv k m f).val) :=
    Subtype.val_injective.comp (chamberAntisymmetricEquiv k m).injective
  have hmul (s t : Finset κ × ℕ) :
      (chamberBlock (k := k) P s) * chamberBlock P t =
        if s = t then chamberBlock P s else 0 := by
    ext1 f
    apply hinj
    let g : Cube k (ProductAction.intervalMeasure m) := (chamberAntisymmetricEquiv k m f).val
    have h := blockProjection_mul (k := k) P s t
    by_cases he : s = t
    · rw [ite_eq_left he] at h
      subst s
      have h' : blockProjection P t (blockProjection P t g) = blockProjection P t g :=
        congrArg (fun A : End (Cube k (ProductAction.intervalMeasure m)) => A g) h
      simp only [ite_true, mul_apply_eq_comp, chamberBlock_apply]
      exact h'
    · rw [ite_eq_right he] at h
      have h' : blockProjection P s (blockProjection P t g) = 0 :=
        congrArg (fun A : End (Cube k (ProductAction.intervalMeasure m)) => A g) h
      simp only [he, ite_false, mul_apply_eq_comp, chamberBlock_apply, zero_apply, map_zero,
        Submodule.coe_zero]
      exact h'
  refine ⟨?_, hmul, ?_, fun s => ?_⟩
  · ext1 f
    apply hinj
    let g : Cube k (ProductAction.intervalMeasure m) := (chamberAntisymmetricEquiv k m f).val
    have h : (∑ s ∈ signatures k κ, blockProjection P s) g =
        (1 : End (Cube k (ProductAction.intervalMeasure m))) g :=
      congrArg (fun A : End (Cube k (ProductAction.intervalMeasure m)) => A g)
        (sum_blockProjection (k := k) P)
    have h' : (∑ s ∈ signatures k κ, blockProjection (k := k) P s g) = g := by
      rw [← _root_.sum_apply]
      exact h
    simp only [_root_.sum_apply, one_apply_eq_self, map_sum, AddSubmonoidClass.coe_finsetSum,
      chamberBlock_apply]
    exact h'
  · intro s
    have h := blockProjection_commute (k := k) P _ hP s
    rw [← ProductAction.continuedCauchyProductOp_eq_actOn k hN hm hb] at h
    ext1 f
    apply hinj
    change (chamberAntisymmetricEquiv k m
        (CauchyCompoundOperator.continuedCauchyCompoundOp k hN hm hb (chamberBlock P s f))).val =
      (chamberAntisymmetricEquiv k m
        (chamberBlock P s (CauchyCompoundOperator.continuedCauchyCompoundOp k hN hm hb f))).val
    rw [← continuedCauchyProductOp_intertwines hN hm hb, chamberBlock_apply,
      chamberBlock_apply, ← continuedCauchyProductOp_intertwines hN hm hb]
    exact congrArg (fun A : End (Cube k (ProductAction.intervalMeasure m)) =>
      A (chamberAntisymmetricEquiv k m f).val) h.eq
  · have hi : IsIdempotentElem (chamberBlock (k := k) P s) := by
      simpa only [IsIdempotentElem, ite_true] using hmul s s
    exact hi.isClosed_range

/-- A signature of total size different from the number of slots contributes zero on the
signed sector. -/
theorem blockProjection_eq_zero_of_size (P : ScalarSplit κ μ) (s : Finset κ × ℕ)
    (hsize : s.1.card + s.2 ≠ k) {f : Cube k μ} (hf : f ∈ antisymmetric k μ) :
    blockProjection P s f = 0 := by
  classical
  rw [blockProjection, _root_.sum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  have has : signature a = s := (mem_filter.mp ha).2
  subst s
  by_contra hne
  have hu (l : κ) : (univ.filter (fun i : Fin k => a i = some l)).card =
      if l ∈ (signature a).1 then 1 else 0 := by
    by_cases hl : l ∈ (signature a).1
    · obtain ⟨i, hi⟩ : ∃ i, a i = some l := by simpa [signature] using hl
      rw [ite_eq_left hl, Finset.card_eq_one]
      refine ⟨i, ?_⟩
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => by
        by_contra hji
        exact hne (assignmentProjection_eq_zero_of_repeat P a hji hj hi hf),
        fun hji => hji.symm ▸ hi⟩
    · rw [ite_eq_right hl, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hl (by simpa [signature] using ⟨i, (mem_filter.mp hi).2⟩)
  have hc := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin k))) (t := (univ : Finset (Option κ)))
    (fun (i : Fin k) (_ : i ∈ univ) => mem_univ (a i))
  rw [Fintype.sum_option] at hc
  simp only [hu, Finset.sum_ite, Finset.sum_const, Nat.nsmul_eq_mul,
    mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter] at hc
  exact hsize (by simpa [signature, add_comm] using hc.symm)

end
end D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks
