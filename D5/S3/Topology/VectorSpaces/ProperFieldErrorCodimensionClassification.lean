/- GID: D5/S3/Topology/VectorSpaces/ProperFieldErrorCodimensionClassification
   generality: G
   mirror-B: D5/B/S3/Topology/VectorSpaces/ProperFieldErrorCodimensionClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.MetricSpace.ProperSpace]
   utility: none
   digest: Properness characterizes the universal finite common-error codimension criterion. -/

module

public import D5.S3.Topology.ProperFieldErrorCodimension
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.Prod

/-! Scalar properness is the exact boundary of the universal finite common-error
codimension criterion. Independent carrier universes are related by linear lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Module
open scoped Topology

universe u v w z
namespace D5.S3.Topology.VectorSpaces.ProperFieldErrorCodimensionClassification

/-- The entire finite common-error criterion, with independent carrier universes. -/
def FiniteErrorCriterion (K : Type u) [NormedField K] : Prop :=
  ∀ (N : ℕ) (F : Type (max u v)) [NormedAddCommGroup F] [NormedSpace K F]
    (M : Submodule K F) (X : ℕ → Type (max u w)) (Y : ℕ → Type (max u z))
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace K (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module K (Y n)]
    (T : ∀ n, X n →ₗ[K] Y n) (I : ∀ n, F →ₗ[K] Y n)
    (G : ∀ n, (Fin N → K) →ₗ[K] Y n),
    (∀ f : F, ∃ (a : ∀ n, X n) (c : ℕ → Fin N → K) (B : ℝ),
      0 ≤ B ∧ ∀ n, ‖a n‖ ≤ B ∧ T n (a n) = I n f + G n (c n)) →
    (∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (f : ℕ → F) (f₀ : F), Tendsto f atTop (𝓝 f₀) →
      ∀ (x : ∀ j, X (φ j)) (B : ℝ), 0 ≤ B →
      (∀ j, ‖x j‖ ≤ B) → (∀ j, T (φ j) (x j) = I (φ j) (f j)) → f₀ ∈ M) →
    FiniteDimensional K (F ⧸ M) ∧ Module.finrank K (F ⧸ M) ≤ N

private theorem bad_sequence {K : Type u} [NormedField K] (h : ¬ ProperSpace K) :
    ∃ (s : ℕ → K) (C : ℝ), (∀ n, ‖s n‖ ≤ C) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : K, ¬ Tendsto (s ∘ φ) atTop (𝓝 a) := by
  classical
  have hb : ∃ (a : K) (r : ℝ), ¬ IsCompact (Metric.closedBall a r) := by
    by_contra! hb
    exact h ⟨hb⟩
  obtain ⟨a, r, hr⟩ := hb
  have hs : ¬ IsSeqCompact (Metric.closedBall a r) := fun hs => hr hs.isCompact
  simp only [IsSeqCompact, not_forall, not_exists, not_and] at hs
  obtain ⟨s, hs, hn⟩ := hs
  refine ⟨s, max r 0 + ‖a‖, ?_, ?_⟩
  · intro n
    calc
      ‖s n‖ = ‖(s n - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖s n - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ max r 0 + ‖a‖ := add_le_add
        ((show ‖s n - a‖ ≤ r by
          simpa only [Metric.mem_closedBall, dist_eq_norm] using hs n).trans
          (le_max_left r 0)) (le_refl _)
  · intro φ hφ b ht
    have hmem : b ∈ Metric.closedBall a r :=
      Metric.isClosed_closedBall.mem_of_tendsto ht (Eventually.of_forall fun n => hs (φ n))
    exact hn b hmem φ hφ ht

private theorem graph_limit_zero {K : Type u} [NormedField K]
    (s : ℕ → K) (C : ℝ) (hs : ∀ n, ‖s n‖ ≤ C)
    (hn : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : K,
      ¬ Tendsto (s ∘ φ) atTop (𝓝 a))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : ℕ → K) (a b : K)
    (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto (fun j => s (φ j) * x j) atTop (𝓝 b)) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    have hd := hy.div hx ha
    have he : (fun j => s (φ j) * x j / x j) =ᶠ[atTop] s ∘ φ := by
      filter_upwards [hx.eventually_ne ha] with j hj
      simp [hj]
    exact hn φ hφ (b / a) (hd.congr' he)
  subst a
  have hz : Tendsto (fun j => s (φ j) * x j) atTop (𝓝 0) :=
    Filter.isBoundedUnder_le_mul_tendsto_zero
      (isBoundedUnder_of ⟨C, fun j => hs (φ j)⟩) hx
  exact ⟨rfl, tendsto_nhds_unique hy hz⟩

/-- The universal finite common-error codimension criterion holds exactly for
proper normed fields, with their original norm. -/
theorem finite_error_criterion_iff_proper (K : Type u) [NormedField K] :
    FiniteErrorCriterion.{u,v,w,z} K ↔ ProperSpace K := by
  classical
  constructor
  · intro hc
    by_contra hp
    obtain ⟨s, C, hs, hn⟩ := bad_sequence hp
    let A := ULift.{v} (K × K)
    let E := ULift.{w} K
    let H := ULift.{z} (K × K)
    let eA : A ≃ₗ[K] K × K := ULift.moduleEquiv
    let eE : E ≃ₗ[K] K := ULift.moduleEquiv
    let eH : H ≃ₗ[K] K × K := ULift.moduleEquiv
    let t (n : ℕ) : K →ₗ[K] K × K :=
      { toFun := fun x => (x, s n * x)
        map_add' := by intro x y; ext <;> simp [mul_add]
        map_smul' := by intro c x; ext <;> simp [smul_eq_mul, mul_left_comm] }
    let g : (Fin 1 → K) →ₗ[K] K × K :=
      { toFun := fun c => (0, c 0)
        map_add' := by intro c d; ext <;> simp
        map_smul' := by intro c d; ext <;> simp }
    let T (n : ℕ) : E →ₗ[K] H := eH.symm.toLinearMap.comp ((t n).comp eE.toLinearMap)
    let I (_ : ℕ) : A →ₗ[K] H := eH.symm.toLinearMap.comp eA.toLinearMap
    let G (_ : ℕ) : (Fin 1 → K) →ₗ[K] H := eH.symm.toLinearMap.comp g
    have hsolve : ∀ f : A, ∃ (x : ℕ → E) (c : ℕ → Fin 1 → K) (B : ℝ),
        0 ≤ B ∧ ∀ n, ‖x n‖ ≤ B ∧ T n (x n) = I n f + G n (c n) := by
      intro f
      refine ⟨fun _ => eE.symm (eA f).1,
        fun n _ => s n * (eA f).1 - (eA f).2, ‖(eA f).1‖, norm_nonneg _, ?_⟩
      intro n
      constructor
      · exact le_rfl
      · apply eH.injective
        ext <;> simp [T, I, G, t, g, eH, eE, eA]
    have hlimit : ∀ (φ : ℕ → ℕ), StrictMono φ →
        ∀ (f : ℕ → A) (f₀ : A), Tendsto f atTop (𝓝 f₀) →
        ∀ (x : ℕ → E) (B : ℝ), 0 ≤ B → (∀ j, ‖x j‖ ≤ B) →
        (∀ j, T (φ j) (x j) = I (φ j) (f j)) → f₀ ∈ (⊥ : Submodule K A) := by
      intro φ hφ f f₀ hf x B hB hx he
      have heq (j : ℕ) : (x j).down = (f j).down.1 ∧
          s (φ j) * (x j).down = (f j).down.2 := by
        have h := congrArg ULift.down (he j)
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have hf' := continuous_uliftDown.tendsto f₀ |>.comp hf
      have hx' : Tendsto (fun j => (x j).down) atTop (𝓝 f₀.down.1) := by
        exact ((continuous_fst.tendsto f₀.down).comp hf').congr'
          (Eventually.of_forall fun j => (heq j).1.symm)
      have hy' : Tendsto (fun j => s (φ j) * (x j).down) atTop (𝓝 f₀.down.2) := by
        exact ((continuous_snd.tendsto f₀.down).comp hf').congr'
          (Eventually.of_forall fun j => (heq j).2.symm)
      obtain ⟨ha, hb⟩ := graph_limit_zero s C hs hn φ hφ _ _ _ hx' hy'
      change f₀ = 0
      apply ULift.ext
      exact Prod.ext ha hb
    have hout := hc 1 A (⊥ : Submodule K A) (fun _ => E) (fun _ => H)
      T I G hsolve hlimit
    have hrank : Module.finrank K (A ⧸ (⊥ : Submodule K A)) = 2 := by
      rw [(Submodule.quotEquivOfEqBot (⊥ : Submodule K A) rfl).finrank_eq,
        eA.finrank_eq]
      simp
    have : (2 : ℕ) ≤ 1 := hrank ▸ hout.2
    exact (by decide : ¬ (2 : ℕ) ≤ 1) this
  · intro hp
    have := hp
    intro N F _ _ M X Y _ _ _ _ T I G hsolve hlimit
    let LX (n : ℕ) := ULift.{max u z} (X n)
    let LY (n : ℕ) := ULift.{max u w} (Y n)
    let ex (n : ℕ) : LX n ≃ₗ[K] X n := ULift.moduleEquiv
    let ey (n : ℕ) : LY n ≃ₗ[K] Y n := ULift.moduleEquiv
    let TT (n : ℕ) := (ey n).symm.toLinearMap.comp ((T n).comp (ex n).toLinearMap)
    let II (n : ℕ) := (ey n).symm.toLinearMap.comp (I n)
    let GG (n : ℕ) := (ey n).symm.toLinearMap.comp (G n)
    apply D5.S3.Topology.ProperFieldErrorCodimension.finite_error_codimension
      N M LX LY TT II GG
    · intro f
      obtain ⟨x, c, B, hB, hx⟩ := hsolve f
      refine ⟨fun n => (ex n).symm (x n), c, B, hB, ?_⟩
      intro n
      refine ⟨(hx n).1, ?_⟩
      apply (ey n).injective
      simpa [TT, II, GG] using (hx n).2
    · intro φ hφ f f₀ hf x B hB hx he
      apply hlimit φ hφ f f₀ hf (fun j => ex (φ j) (x j)) B hB hx
      intro j
      simpa [TT, II] using congrArg (ey (φ j)) (he j)

end D5.S3.Topology.VectorSpaces.ProperFieldErrorCodimensionClassification
