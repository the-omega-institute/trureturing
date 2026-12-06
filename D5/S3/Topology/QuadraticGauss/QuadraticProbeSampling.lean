/- GID: D5/S3/Topology/QuadraticGauss/QuadraticProbeSampling
   generality: G
   mirror-B: none(waiver:finite-quadratic-probe-sampling)
   mirror-E: none(waiver:finite-quadratic-probe-sampling)
   anchors: []
   utility: none
   digest: Sharp quadratic Gauss sampling bounds distinguish alternating pairings. -/
module

public import D5.S3.Topology.QuadraticGauss.QuadraticEnhancement
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.LinearCombination

/-! Sampling concerns fixed finite sets of marked backgrounds and the entire
space of enhancements of a fixed pairing. It is not an adaptive protocol or
a reconstruction theorem after fixing a Brown invariant. -/

@[expose] public section

namespace D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling

open QuadraticEnhancement
open Module

variable {H : Type*} [AddCommGroup H] [Module F₂ H] [FiniteDimensional F₂ H]
variable (b : LinearMap.BilinForm F₂ H)

/-- The diagonal becomes a linear functional in characteristic two. -/
private def diagonal (hs : b.IsSymm) : H →ₗ[F₂] F₂ where
  toFun x := b x x
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply]
    rw [hs.eq y x]
    have h : b x y + b x y = 0 := ZModModule.add_self _
    linear_combination h
  map_smul' c x := by
    rcases (by decide : ∀ c : F₂, c = 0 ∨ c = 1) c with rfl | rfl <;> simp

omit [FiniteDimensional F₂ H] in
private theorem anisotropic_finrank_le_one (hs : b.IsSymm) (W : Submodule F₂ H)
    (hW : ∀ t ∈ W, b t t = 0 → t = 0) : finrank F₂ W ≤ 1 := by
  let d : W →ₗ[F₂] F₂ := (diagonal b hs).comp W.subtype
  have hd : Function.Injective d := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro t ht
    apply Subtype.ext
    exact hW t t.property ht
  simpa using d.finrank_le_finrank_of_injective hd

omit [FiniteDimensional F₂ H] in
private theorem differenceSpan_erase [DecidableEq H] (s : Finset H) (a₀ : H) :
    differenceSpan (s : Set H) a₀ =
      Submodule.span F₂ (((s.erase a₀).image (fun a => a + a₀) : Finset H) : Set H) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    by_cases he : a = a₀
    · subst a
      change a₀ + a₀ ∈ Submodule.span F₂
        (((s.erase a₀).image (fun a => a + a₀) : Finset H) : Set H)
      rw [ZModModule.add_self]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_image.mpr
        ⟨a, Finset.mem_erase.mpr ⟨he, ha⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Submodule.subset_span ⟨a, Finset.mem_of_mem_erase ha, rfl⟩

private theorem differenceSpan_finrank_bound
    (s : Finset H) {a₀ : H} (ha₀ : a₀ ∈ s) :
    finrank F₂ (differenceSpan (s : Set H) a₀) + 1 ≤ s.card := by
  classical
  rw [differenceSpan_erase]
  have h := finrank_span_finset_le_card (R := F₂)
    ((s.erase a₀).image (fun a => a + a₀))
  change finrank F₂ (Submodule.span F₂
    (((s.erase a₀).image (fun a => a + a₀) : Finset H) : Set H)) ≤ _ at h
  have hi : ((s.erase a₀).image (fun a => a + a₀)).card ≤ (s.erase a₀).card :=
    Finset.card_image_le
  have hc := Finset.card_erase_add_one ha₀
  omega

/-- A finite set satisfying the all-enhancement isotropy criterion needs at
least the ambient dimension many marked backgrounds. -/
theorem sampling_card_lower (hs : b.IsSymm) (hnd : b.Nondegenerate)
    (s : Finset H) {a₀ : H} (ha₀ : a₀ ∈ s)
    (hW : ∀ t ∈ probeKernel b (s : Set H) a₀, b t t = 0 → t = 0) :
    finrank F₂ H ≤ s.card := by
  classical
  have hd := differenceSpan_finrank_bound s ha₀
  have hw := anisotropic_finrank_le_one b hs (probeKernel b (s : Set H) a₀) hW
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := b)
    (differenceSpan (s : Set H) a₀)
  rw [hnd.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at hsum
  change finrank F₂ (differenceSpan (s : Set H) a₀) +
    finrank F₂ (probeKernel b (s : Set H) a₀) = finrank F₂ H at hsum
  omega

/-- For an alternating pairing the zero baseline counts as an extra absolute
sample: every nonempty identifying finite probe set needs at least n+1 points. -/
theorem alternating_sampling_card_lower (hnd : b.Nondegenerate)
    (halt : b.IsAlt) (s : Finset H) {a₀ : H} (ha₀ : a₀ ∈ s)
    (hW : ∀ t ∈ probeKernel b (s : Set H) a₀, b t t = 0 → t = 0) :
    finrank F₂ H + 1 ≤ s.card := by
  classical
  have hd := differenceSpan_finrank_bound s ha₀
  have hw : probeKernel b (s : Set H) a₀ = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    exact hW t ht (halt t)
  have horth := LinearMap.BilinForm.finrank_orthogonal (B := b) hnd
    (differenceSpan (s : Set H) a₀)
  change finrank F₂ (probeKernel b (s : Set H) a₀) = _ at horth
  rw [hw, finrank_bot] at horth
  have hle := Submodule.finrank_le (differenceSpan (s : Set H) a₀)
  omega

omit [FiniteDimensional F₂ H] in
private theorem differenceSpan_zero (P : Set H) :
    differenceSpan P 0 = Submodule.span F₂ P := by
  simp [differenceSpan]

private theorem subspace_has_probes (V : Submodule F₂ H) :
    ∃ s : Finset H, 0 ∈ s ∧ s.card ≤ finrank F₂ V + 1 ∧
      differenceSpan (s : Set H) 0 = V := by
  classical
  let e := Module.finBasis F₂ V
  let g : Fin (finrank F₂ V) → H := fun i => (e i : H)
  let s : Finset H := insert 0 (Finset.univ.image g)
  refine ⟨s, Finset.mem_insert_self _ _, ?_, ?_⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      (by simpa using (Finset.card_image_le (s := Finset.univ) (f := g))) 1)
  · rw [differenceSpan_zero]
    have hg : Submodule.span F₂ (Set.range g) = V := by
      change Submodule.span F₂ (Set.range (V.subtype ∘ e)) = V
      rw [Set.range_comp, Submodule.span_image, e.span_eq]
      simp
    have hs : (s : Set H) = insert 0 (Set.range g) := by
      ext x
      simp [s]
    rw [hs, Submodule.span_insert_zero, hg]

/-- Zero together with a basis provides at most n+1 absolute marked probes. -/
theorem spanning_probes_exist (hs : b.IsSymm) (hnd : b.Nondegenerate) :
    ∃ s : Finset H, 0 ∈ s ∧ s.card ≤ finrank F₂ H + 1 ∧
      ∀ t ∈ probeKernel b (s : Set H) 0, b t t = 0 → t = 0 := by
  obtain ⟨s, h0, hc, hv⟩ := subspace_has_probes (⊤ : Submodule F₂ H)
  refine ⟨s, h0, by simpa using hc, ?_⟩
  intro t ht _
  have hw : probeKernel b (s : Set H) 0 = ⊥ := by
    unfold probeKernel
    rw [hv, LinearMap.BilinForm.orthogonal_top_eq_ker hs.isRefl]
    exact hnd.ker_eq_bot
  simpa [hw] using ht

/-- An anisotropic vector permits one fewer absolute sample: take zero and
a basis of its perpendicular hyperplane. -/
theorem anisotropic_probes_exist (hs : b.IsSymm) (hnd : b.Nondegenerate)
    {t : H} (ht : b t t ≠ 0) :
    ∃ s : Finset H, 0 ∈ s ∧ s.card ≤ finrank F₂ H ∧
      ∀ x ∈ probeKernel b (s : Set H) 0, b x x = 0 → x = 0 := by
  have ht0 : t ≠ 0 := by
    intro h
    apply ht
    simp [h]
  let L : Submodule F₂ H := F₂ ∙ t
  let V := b.orthogonal L
  obtain ⟨s, h0, hc, hv⟩ := subspace_has_probes V
  have hL : finrank F₂ L = 1 := finrank_span_singleton ht0
  have hn := Submodule.finrank_le L
  rw [hL] at hn
  have hrank : finrank F₂ V + 1 = finrank F₂ H := by
    have ho := LinearMap.BilinForm.finrank_orthogonal (B := b) hnd L
    change finrank F₂ V = _ at ho
    rw [hL] at ho
    omega
  refine ⟨s, h0, hrank ▸ hc, ?_⟩
  have hw : probeKernel b (s : Set H) 0 = L := by
    unfold probeKernel
    rw [hv]
    exact LinearMap.BilinForm.orthogonal_orthogonal hnd hs.isRefl L
  intro x hx hxx
  rw [hw] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rcases (by decide : ∀ c : F₂, c = 0 ∨ c = 1) c with rfl | rfl
  · simp
  · exfalso
    apply ht
    simpa using hxx

variable [Fintype H]

/-- Normalized phase observations need exactly a basis worth of samples,
including the empty basis in dimension zero. A physical implementation that
forms ratios must separately acquire its zero-background reference. -/
theorem normalized_sampling_optimal (q₀ : Enhancement b) (hs : b.IsSymm)
    (hnd : b.Nondegenerate) :
    (∃ s : Finset H, s.card = finrank F₂ H ∧ Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.normalizedGaussResponse a)) ∧
    (∀ s : Finset H, Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.normalizedGaussResponse a) →
        finrank F₂ H ≤ s.card) := by
  classical
  constructor
  · let e := Module.finBasis F₂ H
    let s : Finset H := Finset.univ.image e
    have hset : (s : Set H) = Set.range e := by
      ext x
      simp [s]
    have hspan : Submodule.span F₂ (s : Set H) = ⊤ := by
      rw [hset]
      exact e.span_eq
    have hc : s.card = finrank F₂ H := by
      dsimp [s]
      rw [Finset.card_image_of_injective _ e.injective]
      simp
    exact ⟨s, hc, (q₀.normalized_injective_iff hs hnd (s : Set H)).mpr hspan⟩
  · intro s hi
    have hs' := (q₀.normalized_injective_iff hs hnd (s : Set H)).mp hi
    have hc := finrank_span_finset_le_card (R := F₂) s
    change finrank F₂ (Submodule.span F₂ (s : Set H)) ≤ s.card at hc
    rw [hs'] at hc
    simpa using hc

/-- In dimension zero the enhancement is unique, so no probe is required. -/
theorem zero_dimensional_absolute (hzero : finrank F₂ H = 0) :
    Function.Injective
      (fun q : Enhancement b => fun a : (∅ : Set H) => q.gaussResponse a) := by
  have : Subsingleton H := Module.finrank_zero_iff.mp hzero
  intro q r _
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  simp [hx]

private theorem identifying_nonempty (q₀ : Enhancement b) (hnd : b.Nondegenerate)
    (hn : 0 < finrank F₂ H) (s : Finset H)
    (hi : Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.gaussResponse a)) :
    s.Nonempty := by
  classical
  by_contra he
  have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
  have : Nontrivial H := Module.finrank_pos_iff.mp hn
  obtain ⟨t, ht⟩ := exists_ne (0 : H)
  have hobs : (fun a : (s : Set H) => (q₀.twist t).gaussResponse a) =
      (fun a : (s : Set H) => q₀.gaussResponse a) := by
    funext a
    exact False.elim (by simpa [hs] using a.property)
  have hq : q₀.twist t = q₀.twist 0 := by
    apply hi
    simpa [Enhancement.twist, Enhancement.twistLinear] using hobs
  exact ht (q₀.twist_injective hnd hq)

/-- For positive dimension, every absolute observation that identifies all
enhancements needs at least n probes; for alternating pairings it needs n+1. -/
theorem absolute_sampling_lower (q₀ : Enhancement b) (hs : b.IsSymm)
    (hnd : b.Nondegenerate) (hn : 0 < finrank F₂ H) (s : Finset H)
    (hi : Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.gaussResponse a)) :
    finrank F₂ H ≤ s.card ∧ (b.IsAlt → finrank F₂ H + 1 ≤ s.card) := by
  obtain ⟨a₀, ha₀⟩ := identifying_nonempty b q₀ hnd hn s hi
  have hW := (q₀.absolute_injective_iff hs hnd (s : Set H) ha₀).mp hi
  exact ⟨sampling_card_lower b hs hnd s ha₀ hW,
    fun halt => alternating_sampling_card_lower b hnd halt s ha₀ hW⟩

/-- The alternating lower bound is attained by zero and a basis. -/
theorem alternating_absolute_optimal (q₀ : Enhancement b) (hs : b.IsSymm)
    (hnd : b.Nondegenerate) (halt : b.IsAlt) (hn : 0 < finrank F₂ H) :
    ∃ s : Finset H, s.card = finrank F₂ H + 1 ∧ Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.gaussResponse a) := by
  obtain ⟨s, h0, hc, hW⟩ := spanning_probes_exist b hs hnd
  have hi := (q₀.absolute_injective_iff hs hnd (s : Set H) h0).mpr hW
  have hl := (absolute_sampling_lower b q₀ hs hnd hn s hi).2 halt
  exact ⟨s, Nat.le_antisymm hc hl, hi⟩

/-- The nonalternating lower bound is attained by a perpendicular-hyperplane
basis and the zero background. -/
theorem nonalternating_absolute_optimal (q₀ : Enhancement b) (hs : b.IsSymm)
    (hnd : b.Nondegenerate) (halt : ¬ b.IsAlt) :
    ∃ s : Finset H, s.card = finrank F₂ H ∧ Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.gaussResponse a) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, b t t ≠ 0 := by
    by_contra h
    apply halt
    intro t
    exact not_ne_iff.mp (fun ht => h ⟨t, ht⟩)
  obtain ⟨s, h0, hc, hW⟩ := anisotropic_probes_exist b hs hnd ht
  have hi := (q₀.absolute_injective_iff hs hnd (s : Set H) h0).mpr hW
  have hl := sampling_card_lower b hs hnd s h0 hW
  exact ⟨s, Nat.le_antisymm hc hl, hi⟩

/-- The sharp absolute sample count, with the zero-dimensional exception. -/
noncomputable def absoluteSampleCount : ℕ := by
  classical
  exact if finrank F₂ H = 0 then 0 else
    if b.IsAlt then finrank F₂ H + 1 else finrank F₂ H

/-- The complete minimum-sampling theorem: the stated count is attained,
and every fixed finite probe set identifying all enhancements has at least
that many members. The zero-dimensional and empty-probe cases are included. -/
theorem absolute_sampling_optimal (q₀ : Enhancement b) (hnd : b.Nondegenerate) :
    (∃ s : Finset H, s.card = absoluteSampleCount b ∧ Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.gaussResponse a)) ∧
    (∀ s : Finset H, Function.Injective
      (fun q : Enhancement b => fun a : (s : Set H) => q.gaussResponse a) →
        absoluteSampleCount b ≤ s.card) := by
  classical
  have hs : b.IsSymm := by
    constructor
    intro x y
    apply (show Function.Injective double from by decide)
    have hx := q₀.quadratic x y
    have hy := q₀.quadratic y x
    rw [add_comm y x] at hy
    have he := hx.symm.trans hy
    rw [add_comm (q₀ y) (q₀ x)] at he
    exact add_left_cancel he
  by_cases hz : finrank F₂ H = 0
  · constructor
    · refine ⟨∅, by simp [absoluteSampleCount, hz], ?_⟩
      intro q r _
      apply zero_dimensional_absolute b hz
      funext a
      exact False.elim a.property
    · intro s _
      simp [absoluteSampleCount, hz]
  · have hn : 0 < finrank F₂ H := Nat.pos_of_ne_zero hz
    by_cases halt : b.IsAlt
    · constructor
      · simpa [absoluteSampleCount, hz, halt] using
          alternating_absolute_optimal b q₀ hs hnd halt hn
      · intro s hi
        simpa [absoluteSampleCount, hz, halt] using
          (absolute_sampling_lower b q₀ hs hnd hn s hi).2 halt
    · constructor
      · simpa [absoluteSampleCount, hz, halt] using
          nonalternating_absolute_optimal b q₀ hs hnd halt
      · intro s hi
        simpa [absoluteSampleCount, hz, halt] using
          (absolute_sampling_lower b q₀ hs hnd hn s hi).1

end D5.S3.Topology.QuadraticGauss.QuadraticProbeSampling
