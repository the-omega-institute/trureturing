/- GID: D5/S3/Algebra/PlaneClosedLie/Classification
   generality: G
   mirror-B: D5/B/S3/Algebra/PlaneClosedLie/Classification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Lie.Subalgebra]
   utility: none
   digest: Lie algebras in which X, Y and [X, Y] always span a subalgebra are classified. -/
import D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Lie algebras in which every plane closes up after one bracket

A Lie algebra is *plane-closed* if the span of `X, Y, [X, Y]` is a subalgebra for all `X, Y`.

* `planeClosed_tfae`: equivalent forms of the condition, among them that two elements never generate
  more than three dimensions.
* `planeClosed_iff_classification`: over a field in which `3` is invertible, and in any dimension,
  the plane-closed Lie algebras are those with `[X, [Y, Z]] = 0`, the two solvable families
  `IsQuadraticExtension` and `IsGradedExtension`, and the three-dimensional algebras
  `[b₀, b₁] = b₂`, `[b₁, b₂] = α b₀`, `[b₂, b₀] = β b₁` with `α β ≠ 0`.
* `planeClosed_iff_of_invariantForm`: if there is a nondegenerate invariant bilinear form and `2` is
  invertible as well, only the first and the last kind remain.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Algebra.PlaneClosedLie.Classification

open Module Submodule
open D5.S3.Algebra.PlaneClosedLie.QuadraticDirection

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- For all `X, Y` the span of `X, Y, [X, Y]` is a subalgebra. -/
def PlaneClosed (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : Prop :=
  ∀ X Y : L, ∃ S : LieSubalgebra K L, S.toSubmodule = span K {X, Y, ⁅X, Y⁆}

/-- `L` has a basis with `[b₀, b₁] = b₂`, `[b₁, b₂] = α b₀`, `[b₂, b₀] = β b₁`, where `α β ≠ 0`. -/
def IsThreeDimensionalSimple (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (α β : K) :
    Prop :=
  α ≠ 0 ∧ β ≠ 0 ∧ ∃ b : Basis (Fin 3) K L,
    ⁅b 0, b 1⁆ = b 2 ∧ ⁅b 1, b 2⁆ = α • b 0 ∧ ⁅b 2, b 0⁆ = β • b 1

section Reformulations

private theorem exists_decomposition {t : L} {V : Submodule K L} (h : IsCompl (K ∙ t) V) (X : L) :
    ∃ (a : K) (u : L), u ∈ V ∧ X = a • t + u := by
  have hX : X ∈ (K ∙ t) ⊔ V := by rw [h.sup_eq_top]; trivial
  obtain ⟨x, hx, u, hu, e⟩ := mem_sup.mp hX
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hx
  exact ⟨a, u, hu, by rw [ha, e]⟩

/-- It is enough to test the bracket `[X, [X, Y]]`. -/
private theorem planeClosed_iff_mem :
    PlaneClosed K L ↔ ∀ X Y : L, ⁅X, ⁅X, Y⁆⁆ ∈ span K {X, Y, ⁅X, Y⁆} := by
  constructor
  · intro h X Y
    obtain ⟨S, hS⟩ := h X Y
    have h1 : X ∈ S := by
      rw [← LieSubalgebra.mem_toSubmodule, hS]; exact subset_span (by simp)
    have h2 : ⁅X, Y⁆ ∈ S := by
      rw [← LieSubalgebra.mem_toSubmodule, hS]; exact subset_span (by simp)
    rw [← hS, LieSubalgebra.mem_toSubmodule]
    exact S.lie_mem h1 h2
  · intro h X Y
    have hX : X ∈ span K {X, Y, ⁅X, Y⁆} := subset_span (by simp)
    have hY : Y ∈ span K {X, Y, ⁅X, Y⁆} := subset_span (by simp)
    have hZ : ⁅X, Y⁆ ∈ span K {X, Y, ⁅X, Y⁆} := subset_span (by simp)
    have h1 := h X Y
    have h2 : ⁅Y, ⁅X, Y⁆⁆ ∈ span K {X, Y, ⁅X, Y⁆} := by
      have h3 := h Y X
      obtain ⟨a, b, c, h4⟩ := mem_span_triple.mp h3
      rw [← lie_skew Y X, lie_neg] at h4
      rw [← neg_neg ⁅Y, ⁅X, Y⁆⁆, ← h4]
      refine neg_mem (add_mem (add_mem (smul_mem _ _ hY) (smul_mem _ _ hX)) (smul_mem _ _ ?_))
      exact neg_mem hZ
    refine ⟨{ span K {X, Y, ⁅X, Y⁆} with lie_mem' := ?_ }, rfl⟩
    intro x y hx hy
    obtain ⟨a, b, c, rfl⟩ := mem_span_triple.mp hx
    obtain ⟨a', b', c', rfl⟩ := mem_span_triple.mp hy
    have e : ⁅a • X + b • Y + c • ⁅X, Y⁆, a' • X + b' • Y + c' • ⁅X, Y⁆⁆ =
        (a * b' - b * a') • ⁅X, Y⁆ + (a * c' - c * a') • ⁅X, ⁅X, Y⁆⁆ +
          (b * c' - c * b') • ⁅Y, ⁅X, Y⁆⁆ := by
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self]
      rw [← lie_skew Y X, ← lie_skew ⁅X, Y⁆ X, ← lie_skew ⁅X, Y⁆ Y]
      module
    change ⁅a • X + b • Y + c • ⁅X, Y⁆, a' • X + b' • Y + c' • ⁅X, Y⁆⁆ ∈ span K {X, Y, ⁅X, Y⁆}
    rw [e]
    exact add_mem (add_mem (smul_mem _ _ hZ) (smul_mem _ _ h1)) (smul_mem _ _ h2)

/-- The closure says exactly that two elements generate at most three dimensions. -/
private theorem planeClosed_iff_rank :
    PlaneClosed K L ↔ ∀ X Y : L, Module.rank K (LieSubalgebra.lieSpan K L {X, Y}) ≤ 3 := by
  constructor
  · intro h X Y
    obtain ⟨S, hS⟩ := h X Y
    have h1 : LieSubalgebra.lieSpan K L {X, Y} ≤ S := by
      rw [LieSubalgebra.lieSpan_le]
      intro z hz
      have : z ∈ S.toSubmodule := by
        rw [hS]
        apply subset_span
        rcases hz with rfl | hz
        · simp
        · rw [Set.mem_singleton_iff] at hz; simp [hz]
      exact this
    have h2 : Module.rank K (LieSubalgebra.lieSpan K L {X, Y}).toSubmodule ≤
        Module.rank K S.toSubmodule := Submodule.rank_mono h1
    refine h2.trans ?_
    rw [hS]
    classical
    have h3 : ({X, Y, ⁅X, Y⁆} : Set L) = (({X, Y, ⁅X, Y⁆} : Finset L) : Set L) := by simp
    rw [h3]
    refine (rank_span_finset_le _).trans ?_
    exact_mod_cast Finset.card_le_three
  · intro h
    rw [planeClosed_iff_mem]
    intro X Y
    set S := LieSubalgebra.lieSpan K L {X, Y} with hS
    have hX : X ∈ S := LieSubalgebra.subset_lieSpan (by simp)
    have hY : Y ∈ S := LieSubalgebra.subset_lieSpan (by simp)
    have hZ : ⁅X, Y⁆ ∈ S := S.lie_mem hX hY
    have hW : ⁅X, ⁅X, Y⁆⁆ ∈ S := S.lie_mem hX hZ
    have hrk : Module.rank K S ≤ 3 := h X Y
    have hfin : Module.Finite K S := by
      apply Module.rank_lt_aleph0_iff.mp
      exact hrk.trans_lt (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3))
    have hfr : finrank K S ≤ 3 := finrank_le_of_rank_le (by exact_mod_cast hrk)
    have hdep : ¬ LinearIndependent K ![(⟨X, hX⟩ : S), ⟨Y, hY⟩, ⟨_, hZ⟩, ⟨_, hW⟩] := by
      intro hl
      have := hl.fintype_card_le_finrank
      simp at this
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i, hi⟩ := hdep
    have hg' := congrArg (Subtype.val) hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      SetLike.mk_smul_mk, AddMemClass.mk_add_mk, ZeroMemClass.coe_zero] at hg'
    by_cases h3 : g 3 = 0
    · by_cases h2 : g 2 = 0
      · -- `X` and `Y` are proportional
        have h01 : ⁅X, Y⁆ = 0 := by
          rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hg'
          by_cases h1 : g 1 = 0
          · have h0 : g 0 ≠ 0 := by
              intro h0; apply hi; fin_cases i <;> assumption
            have := congrArg (fun U => ⁅U, Y⁆) hg'
            simpa [h1, h0] using this
          · have := congrArg (fun U => ⁅X, U⁆) hg'
            simpa [h1] using this
        rw [h01, lie_zero]; exact zero_mem _
      · have e : ⁅X, ⁅X, Y⁆⁆ = (-((g 2)⁻¹ * g 1)) • ⁅X, Y⁆ := by
          have h4 := congrArg (fun U => (g 2)⁻¹ • ⁅X, U⁆) hg'
          simp only [h3, zero_smul, add_zero, lie_add, lie_smul, lie_self, smul_zero, zero_add,
            lie_zero, smul_add, smul_smul, inv_mul_cancel₀ h2, one_smul] at h4
          linear_combination (norm := module) h4
        rw [e]; exact smul_mem _ _ (subset_span (by simp))
    · rw [mem_span_triple]
      refine ⟨-((g 3)⁻¹ * g 0), -((g 3)⁻¹ * g 1), -((g 3)⁻¹ * g 2), ?_⟩
      have h4 := congrArg (fun U => (g 3)⁻¹ • U) hg'
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h3, one_smul, smul_zero] at h4
      linear_combination (norm := module) -h4

/-- Polarisation and the Jacobi identity: `[X, [X, Y]] ∈ W` for all `X, Y` in a subspace `U`
gives `[X, [Y, Z]] ∈ W` for all `X, Y, Z ∈ U`. -/
private theorem triple_mem_of_double_mem (h3 : (3 : K) ≠ 0) {U W : Submodule K L}
    (h : ∀ X ∈ U, ∀ Y ∈ U, ⁅X, ⁅X, Y⁆⁆ ∈ W) {X Y Z : L} (hX : X ∈ U) (hY : Y ∈ U) (hZ : Z ∈ U) :
    ⁅X, ⁅Y, Z⁆⁆ ∈ W := by
  have pol : ∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U, ⁅A, ⁅B, C⁆⁆ + ⁅B, ⁅A, C⁆⁆ ∈ W := by
    intro A hA B hB C hC
    have h1 := h _ (add_mem hA hB) C hC
    have h2 : ⁅A, ⁅B, C⁆⁆ + ⁅B, ⁅A, C⁆⁆ =
        ⁅A + B, ⁅A + B, C⁆⁆ - ⁅A, ⁅A, C⁆⁆ - ⁅B, ⁅B, C⁆⁆ := by
      simp only [add_lie, lie_add]; abel
    rw [h2]
    exact sub_mem (sub_mem h1 (h A hA C hC)) (h B hB C hC)
  have e : (3 : K) • ⁅X, ⁅Y, Z⁆⁆ =
      (⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅X, Z⁆⁆) - (⁅X, ⁅Z, Y⁆⁆ + ⁅Z, ⁅X, Y⁆⁆) := by
    have j := lie_jacobi X Y Z
    rw [← lie_skew Z X, lie_neg] at j
    rw [← lie_skew Z Y, lie_neg]
    linear_combination (norm := module) j
  have h1 : (3 : K) • ⁅X, ⁅Y, Z⁆⁆ ∈ W := by
    rw [e]; exact sub_mem (pol X hX Y hY Z hZ) (pol X hX Z hZ Y hY)
  have h2 := smul_mem W (3 : K)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ h3, one_smul] at h2

/-- In a plane-closed algebra `U + [U, U]` is a subalgebra for every subspace `U`. -/
private theorem planeClosed_iff_sup (h3 : (3 : K) ≠ 0) :
    PlaneClosed K L ↔ ∀ U : Submodule K L, ∃ S : LieSubalgebra K L,
      S.toSubmodule = U ⊔ span K {Z | ∃ X ∈ U, ∃ Y ∈ U, ⁅X, Y⁆ = Z} := by
  constructor
  · intro h U
    rw [planeClosed_iff_mem] at h
    set D : Submodule K L := span K {Z | ∃ X ∈ U, ∃ Y ∈ U, ⁅X, Y⁆ = Z} with hD
    have hUW : U ≤ U ⊔ D := le_sup_left
    have hbr : ∀ X ∈ U, ∀ Y ∈ U, ⁅X, Y⁆ ∈ U ⊔ D := fun X hX Y hY =>
      (le_sup_right : D ≤ U ⊔ D) (subset_span ⟨X, hX, Y, hY, rfl⟩)
    have h1 : ∀ X ∈ U, ∀ Y ∈ U, ⁅X, ⁅X, Y⁆⁆ ∈ U ⊔ D := by
      intro X hX Y hY
      refine span_le.mpr ?_ (h X Y)
      intro Z hZ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl | rfl
      · exact hUW hX
      · exact hUW hY
      · exact hbr X hX Y hY
    -- `U` acts on `U + [U, U]`
    have hact : ∀ X ∈ U, ∀ W ∈ U ⊔ D, ⁅X, W⁆ ∈ U ⊔ D := by
      intro X hX W hW
      obtain ⟨A, hA, B, hB, rfl⟩ := mem_sup.mp hW
      rw [lie_add]
      refine add_mem (hbr X hX A hA) ?_
      clear hW
      induction hB using span_induction with
      | mem B hB =>
        obtain ⟨Y, hY, Z, hZ, rfl⟩ := hB
        exact triple_mem_of_double_mem h3 h1 hX hY hZ
      | zero => simp
      | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
      | smul c x _ hx => rw [lie_smul]; exact smul_mem _ _ hx
    refine ⟨{ U ⊔ D with lie_mem' := ?_ }, rfl⟩
    intro W W' hW hW'
    change ⁅W, W'⁆ ∈ U ⊔ D
    replace hW : W ∈ U ⊔ D := hW
    replace hW' : W' ∈ U ⊔ D := hW'
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_sup.mp hW
    rw [add_lie]
    refine add_mem (hact A hA W' hW') ?_
    clear hW
    induction hB using span_induction with
    | mem B hB =>
      obtain ⟨Y, hY, Z, hZ, rfl⟩ := hB
      rw [lie_lie]
      exact sub_mem (hact Y hY _ (hact Z hZ _ hW')) (hact Z hZ _ (hact Y hY _ hW'))
    | zero => simp
    | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_lie]; exact smul_mem _ _ hx
  · intro h X Y
    obtain ⟨S, hS⟩ := h (span K {X, Y})
    refine ⟨S, hS.trans (le_antisymm (sup_le ?_ ?_) ?_)⟩
    · exact span_mono (by simp [Set.insert_subset_iff])
    · rw [span_le]
      rintro Z ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
      obtain ⟨a', b', rfl⟩ := mem_span_pair.mp hy
      have e : ⁅a • X + b • Y, a' • X + b' • Y⁆ = (a * b' - b * a') • ⁅X, Y⁆ := by
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self]
        rw [← lie_skew Y X]
        module
      rw [e]
      exact smul_mem _ _ (subset_span (by simp))
    · rw [span_le]
      intro Z hZ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
      have hX : X ∈ span K {X, Y} := subset_span (by simp)
      have hY : Y ∈ span K {X, Y} := subset_span (by simp)
      rcases hZ with rfl | rfl | rfl
      · exact (le_sup_left : span K {Z, Y} ≤ _) hX
      · exact (le_sup_left : span K {X, Z} ≤ _) hY
      · exact mem_sup_right (subset_span ⟨X, hX, Y, hY, rfl⟩)

/-- **Equivalent forms.** Over any field the following agree: the span of `X, Y, [X, Y]` is always a
subalgebra; it always contains `[X, [X, Y]]`; two elements always generate a subalgebra of dimension
at most three. If `3` is invertible, they also agree with: `U + [U, U]` is a subalgebra for every
subspace `U`. -/
theorem planeClosed_tfae :
    [PlaneClosed K L,
      ∀ X Y : L, ⁅X, ⁅X, Y⁆⁆ ∈ span K {X, Y, ⁅X, Y⁆},
      ∀ X Y : L, Module.rank K (LieSubalgebra.lieSpan K L {X, Y}) ≤ 3].TFAE ∧
    ((3 : K) ≠ 0 → (PlaneClosed K L ↔ ∀ U : Submodule K L, ∃ S : LieSubalgebra K L,
      S.toSubmodule = U ⊔ span K {Z | ∃ X ∈ U, ∃ Y ∈ U, ⁅X, Y⁆ = Z})) := by
  refine ⟨?_, planeClosed_iff_sup⟩
  tfae_have 1 ↔ 2 := planeClosed_iff_mem
  tfae_have 1 ↔ 3 := planeClosed_iff_rank
  tfae_finish

end Reformulations

section Classification

/-- The shape of `shapes_of_one_direction` that exists only in characteristic two is one of the
three-dimensional algebras of the classification. -/
private theorem threeDimensionalSimple_of_scalar (h2 : (2 : K) = 0) (b : Basis (Fin 3) K L) {a : K}
    (ha : a ≠ 0) (h01 : ⁅b 0, b 1⁆ = b 2) (h20 : ⁅b 2, b 0⁆ = a • b 0)
    (h21 : ⁅b 2, b 1⁆ = a • b 1) : IsThreeDimensionalSimple K L (-(a * a)) (-1) := by
  have h10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew, h01]
  have h02 : ⁅b 0, b 2⁆ = -(a • b 0) := by rw [← lie_skew, h20]
  have h12 : ⁅b 1, b 2⁆ = -(a • b 1) := by rw [← lie_skew, h21]
  have h2' : ∀ Y : L, (2 : K) • Y = 0 := fun Y => by rw [h2, zero_smul]
  have hli : LinearIndependent K ![b 0 + a⁻¹ • b 2, b 1 + b 2, b 2 + a • b 0 + b 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have h := Fintype.linearIndependent_iff.mp b.linearIndependent
      ![g 0 + g 2 * a, g 1 + g 2, g 0 * a⁻¹ + g 1 + g 2] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination (norm := module) hg)
    have e0 : g 0 + g 2 * a = 0 := h 0
    have e1 : g 1 + g 2 = 0 := h 1
    have e2 : g 0 * a⁻¹ + g 1 + g 2 = 0 := h 2
    have g0 : g 0 = 0 := by
      have : g 0 * a⁻¹ = 0 := by linear_combination e2 - e1
      exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero ha)
    have g2 : g 2 = 0 := by
      rw [g0, zero_add] at e0
      exact (mul_eq_zero.mp e0).resolve_right ha
    have g1 : g 1 = 0 := by rw [g2, add_zero] at e1; exact e1
    intro i
    fin_cases i <;> assumption
  have hcard : Fintype.card (Fin 3) = finrank K L := (finrank_eq_card_basis b).symm
  refine ⟨neg_ne_zero.mpr (mul_ne_zero ha ha), neg_ne_zero.mpr one_ne_zero,
    basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, ?_, ?_⟩ <;>
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, add_lie, lie_add, smul_lie, lie_smul, lie_self, h01,
      h02, h10, h12, h20, h21]
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring_nf)) -(h2' (a • b 0))
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring_nf)) h2' ((a * a) • b 0)
  · match_scalars <;> field_simp <;> ring_nf

/-- Let `ad t` be a nonzero idempotent modulo `t` in a plane-closed algebra. Then `L` is `K t` plus
an abelian ideal, or `L = K t ⊕ V ⊕ Z` is graded, or `2 = 0` and `ad t` is the identity modulo
`t`. -/
private theorem shapes_of_idempotent
    (hP : ∀ X Y : L, ⁅X, ⁅X, Y⁆⁆ ∈ span K {X, Y, ⁅X, Y⁆}) {t : L}
    (h : ∀ Y, ∃ r : K, ⁅t, ⁅t, Y⁆⁆ = ⁅t, Y⁆ + r • t) {Y₀ : L} (hY₀ : ⁅t, ⁅t, Y₀⁆⁆ ≠ 0) :
    (∃ V : Submodule K L, IsQuadraticExtension t V 1 0) ∨
    (∃ V Z : Submodule K L, IsGradedExtension t V Z) ∨
    ((2 : K) = 0 ∧ ∀ Y, ∃ r : K, ⁅t, ⁅t, Y⁆⁆ = (0 : K) • ⁅t, Y⁆ + (1 : K) • Y + r • t) := by
  have ht : t ≠ 0 := by rintro rfl; simp at hY₀
  have hcube : ∀ Y : L, ⁅t, ⁅t, ⁅t, Y⁆⁆⁆ = ⁅t, ⁅t, Y⁆⁆ := by
    intro Y
    obtain ⟨r, hr⟩ := h Y
    conv_lhs => rw [hr]
    simp
  obtain ⟨w, hw, hw0⟩ : ∃ w, ⁅t, w⁆ = w ∧ w ≠ 0 := ⟨_, hcube Y₀, hY₀⟩
  have hker : ∀ {y : L}, ⁅t, ⁅t, y⁆⁆ = 0 → ⁅t, y⁆ = 0 := by
    intro y hy
    obtain ⟨r, hr⟩ := h y
    rw [hy] at hr
    have e0 : ⁅t, y⁆ = (-r) • t := by linear_combination (norm := module) -hr
    obtain ⟨r', hr'⟩ := h ⁅y, w⁆
    have e1 : ⁅t, ⁅y, w⁆⁆ = (-r) • w + ⁅y, w⁆ := by rw [leibniz_lie, e0, smul_lie, hw]
    rw [e1, lie_add, lie_smul, hw, e1] at hr'
    have e2 : r • w = (-r') • t := by linear_combination (norm := module) -hr'
    have e3 := congrArg (fun U => ⁅t, U⁆) e2
    simp only [lie_smul, hw, lie_self, smul_zero, smul_eq_zero, hw0, or_false] at e3
    rw [e0, e3, neg_zero, zero_smul]
  have hN2 : ∀ {v v' : L}, ⁅t, v⁆ = v → ⁅t, v'⁆ = v' → ⁅t, ⁅v, v'⁆⁆ = (2 : K) • ⁅v, v'⁆ := by
    intro v v' hv hv'
    rw [leibniz_lie, hv, hv']; module
  have hN1 : (2 : K) ≠ 0 → ∀ {v v' : L}, ⁅t, v⁆ = v → ⁅t, v'⁆ = v' → ⁅v, v'⁆ = 0 := by
    intro h2 v v' hv hv'
    obtain ⟨r, hr⟩ := h ⁅v, v'⁆
    have e1 := hN2 hv hv'
    rw [e1, lie_smul, e1] at hr
    have e2 := congrArg (fun U => ⁅t, U⁆) hr
    simp only [lie_smul, lie_add, e1, lie_self, smul_zero, add_zero] at e2
    have e3 : (2 * 2 : K) • ⁅v, v'⁆ = 0 := by linear_combination (norm := module) e2
    exact (smul_eq_zero.mp e3).resolve_left (mul_ne_zero h2 h2)
  have hscal : ∀ {y : L}, ⁅t, y⁆ = 0 → ∀ v : L, ⁅t, v⁆ = v → ∃ c : K, ⁅y, v⁆ = c • v := by
    intro y hy v hv
    have hyt : ⁅y, t⁆ = 0 := by rw [← lie_skew, hy, neg_zero]
    have hvt : ⁅v, t⁆ = -v := by rw [← lie_skew, hv]
    have hyv : ⁅t, ⁅y, v⁆⁆ = ⁅y, v⁆ := by rw [leibniz_lie, hy, hv, zero_lie, zero_add]
    obtain ⟨a, b, c, e⟩ := mem_span_triple.mp (hP (y + v) t)
    have e1 : ⁅y + v, t⁆ = -v := by rw [add_lie, hyt, hvt, zero_add]
    rw [e1, lie_neg, add_lie, lie_self, add_zero] at e
    have e2 := congrArg (fun U => ⁅t, U⁆) e
    simp only [lie_add, lie_smul, lie_neg, hy, hv, hyv, lie_self, smul_zero, zero_add,
      add_zero] at e2
    exact ⟨c - a, by linear_combination (norm := module) e2⟩
  let N1 : Submodule K L :=
    { carrier := {v | ⁅t, v⁆ = v}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, lie_add] at ha hb ⊢; rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, lie_smul] at ha ⊢; rw [ha] }
  let V0 : Submodule K L :=
    { carrier := {y | ⁅t, y⁆ = 0 ∧ ∀ v : L, ⁅t, v⁆ = v → ⁅y, v⁆ = 0}
      add_mem' := fun {a b} ha hb => ⟨by rw [lie_add, ha.1, hb.1, add_zero],
        fun v hv => by rw [add_lie, ha.2 v hv, hb.2 v hv, add_zero]⟩
      zero_mem' := by simp
      smul_mem' := fun c a ha => ⟨by rw [lie_smul, ha.1, smul_zero],
        fun v hv => by rw [smul_lie, ha.2 v hv, smul_zero]⟩ }
  have mN1 : ∀ {v}, v ∈ N1 ↔ ⁅t, v⁆ = v := Iff.rfl
  have mV0 : ∀ {y}, y ∈ V0 ↔ ⁅t, y⁆ = 0 ∧ ∀ v : L, ⁅t, v⁆ = v → ⁅y, v⁆ = 0 := Iff.rfl
  have hV0br : ∀ {a b : L}, a ∈ V0 → b ∈ V0 → ⁅a, b⁆ ∈ V0 := by
    intro a b ha hb
    refine mV0.mpr ⟨by rw [leibniz_lie, ha.1, hb.1, zero_lie, lie_zero, add_zero], ?_⟩
    intro v hv
    rw [lie_lie, hb.2 v hv, ha.2 v hv, lie_zero, lie_zero, sub_zero]
  have hV0ab : ∀ {a m : L}, a ∈ V0 → m ∈ V0 → ⁅a, m⁆ = 0 := by
    -- the closure for `t + a` and `w + m`
    have hs : ∀ {a m : L}, a ∈ V0 → m ∈ V0 → ∃ y : K,
        ⁅a, ⁅a, m⁆⁆ = y • m + (1 - y) • ⁅a, m⁆ := by
      intro a m ha hm
      obtain ⟨x, y, z, e⟩ := mem_span_triple.mp (hP (t + a) (w + m))
      have hd := hV0br ha hm
      have he := hV0br ha hd
      have e1 : ⁅t + a, w + m⁆ = w + ⁅a, m⁆ := by
        rw [add_lie, lie_add, lie_add, hw, hm.1, ha.2 w hw]; module
      have e2 : ⁅t + a, w + ⁅a, m⁆⁆ = w + ⁅a, ⁅a, m⁆⁆ := by
        rw [add_lie, lie_add, lie_add, hw, hd.1, ha.2 w hw]; module
      rw [e1, e2] at e
      have e3 := congrArg (fun U => ⁅t, U⁆) e
      simp only [lie_add, lie_smul, hw, hm.1, hd.1, he.1, ha.1, lie_self, smul_zero, zero_add,
        add_zero] at e3
      have e4 : (y + z - 1) • w = 0 := by linear_combination (norm := module) e3
      have hyz : z = 1 - y := by
        have := (smul_eq_zero.mp e4).resolve_right hw0
        linear_combination this
      have e5 := congrArg (fun U => ⁅U, w⁆) e
      simp only [add_lie, smul_lie, hw, hm.2 w hw, hd.2 w hw, he.2 w hw, ha.2 w hw, lie_self,
        smul_zero, add_zero, smul_eq_zero, hw0, or_false] at e5
      subst hyz
      rw [e5] at e
      exact ⟨y, by linear_combination (norm := module) -e⟩
    -- a fixed vector of `ad a` is zero
    have hfix : ∀ {a n : L}, a ∈ V0 → n ∈ V0 → ⁅a, n⁆ = n → n = 0 := by
      intro a n ha hn e
      obtain ⟨y, hy⟩ := hs hn ha
      have e1 : ⁅n, a⁆ = -n := by rw [← lie_skew, e]
      rw [e1, lie_neg, lie_self, neg_zero] at hy
      by_cases hy0 : y = 0
      · rw [hy0] at hy; linear_combination (norm := module) hy
      · have e2 := congrArg (fun U => ⁅U, n⁆) hy
        simp only [zero_lie, add_lie, smul_lie, e, neg_lie, lie_self, neg_zero, smul_zero,
          add_zero] at e2
        exact (smul_eq_zero.mp e2.symm).resolve_left hy0
    intro a m ha hm
    have hn := hV0br ha hm
    obtain ⟨y, hy⟩ := hs ha hm
    obtain ⟨y', hy'⟩ := hs ha (add_mem ha hm)
    rw [lie_add, lie_self, zero_add, hy] at hy'
    by_cases hyy : y = y'
    · have e : y • a = 0 := by rw [← hyy] at hy'; linear_combination (norm := module) -hy'
      rcases smul_eq_zero.mp e with h0 | h0
      · exact hfix ha hn (by rw [hy, h0]; module)
      · rw [h0, zero_lie]
    · have hne : y' - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyy)
      refine hfix ha hn ?_
      have e1 := congrArg (fun U => ⁅a, U⁆) hy'
      simp only [lie_add, lie_smul, lie_self, zero_add] at e1
      have e2 : (y' - y) • (⁅a, ⁅a, m⁆⁆ - ⁅a, m⁆) = 0 := by linear_combination (norm := module) e1
      exact sub_eq_zero.mp ((smul_eq_zero.mp e2).resolve_left hne)
  have hN1V0 : ∀ {y v : L}, y ∈ V0 → v ∈ N1 → ⁅v, y⁆ = 0 := fun hy hv => by
    rw [← lie_skew, hy.2 _ hv, neg_zero]
  have hsplit : ∀ {y : L}, ⁅t, y⁆ = 0 → ∃ c : K, y - c • t ∈ V0 := by
    intro y hy
    obtain ⟨c, hc⟩ := hscal hy w hw
    refine ⟨c, mV0.mpr ⟨by rw [lie_sub, hy, lie_smul, lie_self, smul_zero, sub_zero], ?_⟩⟩
    intro v hv
    have hyc : ⁅t, y - c • t⁆ = 0 := by rw [lie_sub, hy, lie_smul, lie_self, smul_zero, sub_zero]
    have hw' : ⁅y - c • t, w⁆ = 0 := by rw [sub_lie, hc, smul_lie, hw, sub_self]
    obtain ⟨d, hd⟩ := hscal hyc v hv
    obtain ⟨d', hd'⟩ := hscal hyc (v + w) (by rw [lie_add, hv, hw])
    rw [lie_add, hw', add_zero, hd] at hd'
    by_cases hdd : d = d'
    · have : d • w = 0 := by rw [← hdd] at hd'; linear_combination (norm := module) -hd'
      rw [hd, (smul_eq_zero.mp this).resolve_right hw0, zero_smul]
    · have e1 := congrArg (fun U => ⁅y - c • t, U⁆) hd'
      simp only [lie_smul, lie_add, hw', add_zero] at e1
      have e2 : (d - d') • ⁅y - c • t, v⁆ = 0 := by linear_combination (norm := module) e1
      exact (smul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hdd)
  have hrest : ∀ Y : L, ∃ c : K, Y - ⁅t, ⁅t, Y⁆⁆ - c • t ∈ V0 := fun Y =>
    hsplit (hker (by rw [lie_sub, lie_sub, hcube, hcube, sub_self]))
  have hcompl : IsCompl (K ∙ t) (N1 ⊔ V0) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
      obtain ⟨v, hv, y, hy, e⟩ := mem_sup.mp hx'
      have e1 := congrArg (fun U => ⁅t, U⁆) e
      simp only [lie_add, mN1.mp hv, hy.1, add_zero, lie_smul, lie_self, smul_zero] at e1
      rw [e1, zero_add] at e
      have := congrArg (fun U => ⁅U, w⁆) e
      simp only [hy.2 w hw, smul_lie, hw] at this
      rw [(smul_eq_zero.mp this.symm).resolve_right hw0, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro Y _
      obtain ⟨c, hc⟩ := hrest Y
      have e : Y = c • t + (⁅t, ⁅t, Y⁆⁆ + (Y - ⁅t, ⁅t, Y⁆⁆ - c • t)) := by abel
      rw [e]
      exact add_mem_sup (smul_mem _ _ (mem_span_singleton_self t)) (add_mem_sup (hcube Y) hc)
  by_cases hNN : ∀ v ∈ N1, ∀ v' ∈ N1, ⁅v, v'⁆ = 0
  · left
    refine ⟨N1 ⊔ V0, ht, hcompl, ?_, ?_, ?_⟩
    · intro x hx x' hx'
      obtain ⟨v, hv, y, hy, rfl⟩ := mem_sup.mp hx
      obtain ⟨v', hv', y', hy', rfl⟩ := mem_sup.mp hx'
      rw [add_lie, lie_add, lie_add, hV0ab hy hy', hy.2 _ hv', hN1V0 hy' hv, hNN v hv v' hv']
      simp
    · intro x hx
      obtain ⟨v, hv, y, hy, rfl⟩ := mem_sup.mp hx
      rw [lie_add, hy.1, add_zero, mN1.mp hv]
      exact mem_sup_left hv
    · intro x hx
      obtain ⟨v, hv, y, hy, rfl⟩ := mem_sup.mp hx
      rw [lie_add, hy.1, add_zero, mN1.mp hv, mN1.mp hv]
      module
  right
  have h2 : (2 : K) = 0 := by
    by_contra h2
    exact hNN fun v hv v' hv' => hN1 h2 hv hv'
  by_cases hNV : ∀ v ∈ N1, ∀ v' ∈ N1, ⁅v, v'⁆ ∈ V0
  · left
    refine ⟨N1, V0, ht, hcompl, ?_, hNV, ?_, fun v hv => hv, fun z hz => by
      rw [hz.1, h2, zero_smul]⟩
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      rw [← mN1.mp hx, hx'.1]
    · intro x hx z hz
      obtain ⟨v, hv, y, hy, rfl⟩ := mem_sup.mp hx
      rw [add_lie, hN1V0 hz hv, hV0ab hy hz, add_zero]
  right
  refine ⟨h2, ?_⟩
  push Not at hNV
  obtain ⟨v, hv, v', hv', hvv⟩ := hNV
  obtain ⟨c, hc⟩ := hsplit (y := ⁅v, v'⁆) (by rw [hN2 hv hv', h2, zero_smul])
  have hc0 : c ≠ 0 := by rintro rfl; apply hvv; simpa using hc
  have hvv0 : ⁅v, v'⁆ ≠ 0 := fun h0 => hvv (by rw [h0]; exact zero_mem _)
  have hv0 : v ≠ 0 := by rintro rfl; simp at hvv0
  set z := ⁅v, v'⁆ - c • t with hz
  have hb : ⁅v, v'⁆ = z + c • t := by rw [hz]; abel
  have hvt : ⁅v, t⁆ = -v := by rw [← lie_skew, mN1.mp hv]
  have hall : ∀ m ∈ V0, z = -(c • m) := by
    intro m hm
    have hmt : ⁅m, t⁆ = 0 := by rw [← lie_skew, hm.1, neg_zero]
    obtain ⟨x, y, s, e⟩ := mem_span_triple.mp (hP (t + v + m) v')
    have e1 : ⁅t + v + m, v'⁆ = v' + z + c • t := by
      rw [add_lie, add_lie, mN1.mp hv', hm.2 _ hv', hb]; abel
    have e2 : ⁅t + v + m, v' + z + c • t⁆ = v' + z + c • t - c • v := by
      simp only [add_lie, lie_add, lie_smul, mN1.mp hv', hc.1, lie_self, hb, hN1V0 hc hv, hvt,
        hm.2 _ hv', hV0ab hm hc, hmt]
      module
    rw [e1, e2] at e
    have e3 := congrArg (fun U => ⁅t, U⁆) e
    simp only [lie_add, lie_sub, lie_smul, lie_self, mN1.mp hv, mN1.mp hv', hm.1, hc.1, smul_zero,
      add_zero, zero_add] at e3
    have e4 := congrArg (fun U => ⁅U, v'⁆) e3
    simp only [add_lie, sub_lie, smul_lie, lie_self, smul_zero, add_zero, zero_sub] at e4
    have hx : x = -c := by
      have : (x + c) • ⁅v, v'⁆ = 0 := by linear_combination (norm := module) e4
      linear_combination (smul_eq_zero.mp this).resolve_right hvv0
    have e5 := congrArg (fun U => ⁅v, U⁆) e3
    simp only [lie_add, lie_sub, lie_smul, lie_self, smul_zero, sub_zero, zero_add] at e5
    have hys : y = 1 - s := by
      have : (y + s - 1) • ⁅v, v'⁆ = 0 := by linear_combination (norm := module) e5
      linear_combination (smul_eq_zero.mp this).resolve_right hvv0
    rw [hx, hys] at e
    have e6 := congrArg (fun U => ⁅U, v⁆) e
    have hv'v : ⁅v', v⁆ = -(z + c • t) := by rw [← lie_skew, hb]
    simp only [add_lie, sub_lie, smul_lie, lie_self, mN1.mp hv, hm.2 _ hv, hc.2 _ hv, hv'v,
      smul_zero, add_zero, sub_zero] at e6
    have hs0 : s = 0 := by
      have : (c * (s - 2)) • v = 0 := by linear_combination (norm := module) e6
      have := (smul_eq_zero.mp this).resolve_right hv0
      have := (mul_eq_zero.mp this).resolve_left hc0
      linear_combination this + h2
    rw [hs0] at e
    have e7 : z = -(c • m) - (2 : K) • (c • t) := by linear_combination (norm := module) -e
    rw [e7, h2, zero_smul, sub_zero]
  have hz0 : z = 0 := by simpa using hall 0 (zero_mem _)
  have hV0 : ∀ m ∈ V0, m = 0 := by
    intro m hm
    have := hall m hm
    rw [hz0, eq_comm, neg_eq_zero] at this
    exact (smul_eq_zero.mp this).resolve_left hc0
  intro Y
  obtain ⟨c', hc'⟩ := hrest Y
  have := hV0 _ hc'
  exact ⟨-c', by linear_combination (norm := module) -this⟩

/-- If all operators `ad X` square to zero modulo `X`, the algebra is two-step nilpotent. -/
private theorem nilpotent_of_square (h3 : (3 : K) ≠ 0)
    (hN : ∀ X Y : L, ∃ r : K, ⁅X, ⁅X, Y⁆⁆ = r • X) : ∀ X Y Z : L, ⁅X, ⁅Y, Z⁆⁆ = 0 := by
  have hN' : ∀ X Y : L, ⁅X, ⁅X, Y⁆⁆ = 0 := by
    intro X Y
    obtain ⟨r, hr⟩ := hN X Y
    by_cases hr0 : r = 0
    · rw [hr, hr0, zero_smul]
    obtain ⟨s, hs⟩ := hN ⁅X, Y⁆ X
    have e1 : ⁅⁅X, Y⁆, X⁆ = (-r) • X := by rw [← lie_skew, hr]; module
    rw [e1, lie_smul, e1] at hs
    have e2 := congrArg (fun U => ⁅X, U⁆) hs
    simp only [lie_smul, lie_self, smul_zero, hr] at e2
    rcases smul_eq_zero.mp e2.symm with hs0 | h0
    · rw [hs0, zero_smul, smul_smul, smul_eq_zero] at hs
      rcases hs with h0 | h0
      · exact absurd h0 (mul_ne_zero (neg_ne_zero.mpr hr0) (neg_ne_zero.mpr hr0))
      · rw [h0]; simp
    · rw [hr]; exact h0
  intro X Y Z
  have := triple_mem_of_double_mem (K := K) (U := ⊤) (W := ⊥) h3
    (fun X _ Y _ => by rw [hN' X Y]; exact zero_mem _) (X := X) (Y := Y) (Z := Z)
    trivial trivial trivial
  simpa using this

private theorem planeClosed_of_quadraticExtension {t : L} {V : Submodule K L} {p q : K}
    (h : IsQuadraticExtension t V p q) : PlaneClosed K L := by
  rw [planeClosed_iff_mem]
  intro X Y
  obtain ⟨a, u, hu, rfl⟩ := exists_decomposition h.isCompl X
  obtain ⟨b, v, hv, rfl⟩ := exists_decomposition h.isCompl Y
  have hut : ⁅u, t⁆ = -⁅t, u⁆ := (lie_skew _ _).symm
  have e1 : ⁅a • t + u, b • t + v⁆ = a • ⁅t, v⁆ - b • ⁅t, u⁆ := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h.abelian u hu v hv, hut]
    module
  have hDu := h.abelian u hu _ (h.stable u hu)
  have hDv := h.abelian u hu _ (h.stable v hv)
  rw [mem_span_triple]
  refine ⟨-(a * q * b), a * q * a, a * p, ?_⟩
  rw [e1]
  simp only [add_lie, lie_sub, smul_lie, lie_smul, h.quadratic u hu, h.quadratic v hv,
    hDu, hDv]
  module

private theorem planeClosed_of_gradedExtension {t : L} {V Z : Submodule K L}
    (h : IsGradedExtension t V Z) : PlaneClosed K L := by
  rw [planeClosed_iff_mem]
  intro X Y
  obtain ⟨a, m, hm, rfl⟩ := exists_decomposition h.isCompl X
  obtain ⟨b, m', hm', rfl⟩ := exists_decomposition h.isCompl Y
  obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.mp hm
  obtain ⟨v, hv, y, hy, rfl⟩ := mem_sup.mp hm'
  have hu' : u ∈ V ⊔ Z := mem_sup_left hu
  have hv' : v ∈ V ⊔ Z := mem_sup_left hv
  have hz' : z ∈ V ⊔ Z := mem_sup_right hz
  have hy' : y ∈ V ⊔ Z := mem_sup_right hy
  have hc := h.lie_mem u hu v hv
  have h1 : ⁅u, t⁆ = -u := by rw [← lie_skew, h.one u hu]
  have h2' : ⁅z, t⁆ = (-2 : K) • z := by rw [← lie_skew, h.two z hz]; module
  have h3' : ⁅z, v⁆ = 0 := by rw [← lie_skew, h.central v hv' z hz, neg_zero]
  have h4' : ⁅z, u⁆ = 0 := by rw [← lie_skew, h.central u hu' z hz, neg_zero]
  have e1 : ⁅a • t + (u + z), b • t + (v + y)⁆ =
      a • v + (2 * a) • y - b • u - (2 * b) • z + ⁅u, v⁆ := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h.one v hv, h.two y hy, h1, h2',
      h3', h.central u hu' y hy, h.central z hz' y hy]
    module
  rw [mem_span_triple]
  refine ⟨2 * a * b, -(2 * a * a), 3 * a, ?_⟩
  rw [e1]
  simp only [add_lie, lie_add, lie_sub, smul_lie, lie_smul, lie_self, h.one v hv, h.one u hu,
    h.two y hy, h.two z hz, h.two _ hc, h3', h4', h.central u hu' y hy,
    h.central u hu' z hz, h.central z hz' y hy, h.central u hu' _ hc,
    h.central z hz' _ hc]
  module

/-- Every Lie algebra of dimension at most three is plane-closed. -/
private theorem planeClosed_of_finrank_le_three [FiniteDimensional K L] (h : finrank K L ≤ 3) :
    PlaneClosed K L := by
  rw [planeClosed_iff_rank]
  intro X Y
  refine (Submodule.rank_le (LieSubalgebra.lieSpan K L {X, Y}).toSubmodule).trans ?_
  rw [← finrank_eq_rank]
  exact_mod_cast h

/-- **Classification of the plane-closed Lie algebras** over a field in which `3` is invertible, in
any dimension. The span of `X, Y, [X, Y]` is a subalgebra for all `X, Y` iff all double brackets
vanish, or `L` is `K t` plus an abelian ideal on which `ad t` is quadratic, or `L = K t ⊕ V ⊕ Z`
with weights `1` and `2`, or `L` is three-dimensional with `[b₀, b₁] = b₂`, `[b₁, b₂] = α b₀`,
`[b₂, b₀] = β b₁` and `α β ≠ 0`. In characteristic three the list is not complete: the trace-zero
`3 × 3` matrices modulo the scalar matrices form a plane-closed algebra of dimension seven. -/
theorem planeClosed_iff_classification (h3 : (3 : K) ≠ 0) :
    PlaneClosed K L ↔
      (∀ X Y Z : L, ⁅X, ⁅Y, Z⁆⁆ = 0) ∨
      (∃ (t : L) (V : Submodule K L) (p q : K), IsQuadraticExtension t V p q) ∨
      (∃ (t : L) (V Z : Submodule K L), IsGradedExtension t V Z) ∨
      (∃ α β : K, IsThreeDimensionalSimple K L α β) := by
  constructor
  · intro hP
    have hP' := planeClosed_iff_mem.mp hP
    by_cases hN : ∀ X Y : L, ∃ r : K, ⁅X, ⁅X, Y⁆⁆ = r • X
    · exact Or.inl (nilpotent_of_square h3 hN)
    right
    push Not at hN
    obtain ⟨X, Y₀, hY₀⟩ := hN
    have hX : X ≠ 0 := by rintro rfl; exact hY₀ 0 (by simp)
    -- one quadratic equation for `ad X` modulo `X` with `q ≠ 0`
    have hne0 : ∀ {X : L} {p q : K}, X ≠ 0 → q ≠ 0 →
        (∀ Y, ∃ r : K, ⁅X, ⁅X, Y⁆⁆ = p • ⁅X, Y⁆ + q • Y + r • X) →
        (∃ (t : L) (V : Submodule K L) (p q : K), IsQuadraticExtension t V p q) ∨
        (∃ (t : L) (V Z : Submodule K L), IsGradedExtension t V Z) ∨
        (∃ α β : K, IsThreeDimensionalSimple K L α β) := by
      intro X p q hX hq hpq
      rcases shapes_of_one_direction h3 hX hq hpq with ⟨V, hV⟩ | ⟨-, -, V, Z, hV⟩ |
        ⟨-, b, ω, hω, -, h01, h12, h20⟩ | ⟨h2, b, a, ha, -, h01, h20, h21⟩
      · exact Or.inl ⟨X, V, p, q, hV⟩
      · exact Or.inr (Or.inl ⟨_, V, Z, hV⟩)
      · exact Or.inr (Or.inr ⟨-(ω * q), ω, neg_ne_zero.mpr (mul_ne_zero hω hq), hω, b, h01, h12,
          h20⟩)
      · exact Or.inr (Or.inr ⟨_, _, threeDimensionalSimple_of_scalar h2 b ha h01 h20 h21⟩)
    obtain ⟨p, q, hpq⟩ := quadratic_mod_self_iff.mp (hP' X)
    by_cases hq : q = 0
    swap
    · exact hne0 hX hq hpq
    by_cases hp : p = 0
    · obtain ⟨r, hr⟩ := hpq Y₀
      exact absurd (by rw [hr, hp, hq]; module) (hY₀ r)
    have ht : ∀ Y, ∃ r : K, ⁅p⁻¹ • X, ⁅p⁻¹ • X, Y⁆⁆ = ⁅p⁻¹ • X, Y⁆ + r • (p⁻¹ • X) := by
      intro Y
      obtain ⟨r, hr⟩ := hpq Y
      refine ⟨p⁻¹ * r, ?_⟩
      rw [smul_lie, smul_lie, lie_smul, hr, hq, zero_smul, add_zero]
      match_scalars <;> field_simp
    have hne : ⁅p⁻¹ • X, ⁅p⁻¹ • X, Y₀⁆⁆ ≠ 0 := by
      rw [smul_lie, smul_lie, lie_smul]
      refine smul_ne_zero (inv_ne_zero hp) (smul_ne_zero (inv_ne_zero hp) ?_)
      intro h0; exact hY₀ 0 (by rw [h0, zero_smul])
    rcases shapes_of_idempotent hP' ht hne with ⟨V, hV⟩ | ⟨V, Z, hV⟩ | ⟨-, h1⟩
    · exact Or.inl ⟨_, V, 1, 0, hV⟩
    · exact Or.inr (Or.inl ⟨_, V, Z, hV⟩)
    · exact hne0 (smul_ne_zero (inv_ne_zero hp) hX) one_ne_zero h1
  · rintro (h | ⟨t, V, p, q, h⟩ | ⟨t, V, Z, h⟩ | ⟨α, β, -, -, b, -⟩)
    · rw [planeClosed_iff_mem]
      intro X Y
      rw [h]; exact zero_mem _
    · exact planeClosed_of_quadraticExtension h
    · exact planeClosed_of_gradedExtension h
    · have := Module.Finite.of_basis b
      exact planeClosed_of_finrank_le_three (by simpa using (finrank_eq_card_basis b).le)

end Classification

section InvariantForm

/-- **With an invariant form.** Suppose an invariant bilinear form on `L` has trivial left kernel.
Then `L` is plane-closed iff all double brackets vanish or `L` is three-dimensional with the
relations above. The dimension is arbitrary and the form need not be symmetric.

Both `2` and `3` have to be invertible. In characteristic two take the basis `t, u, v, z` with
`[t, u] = u`, `[t, v] = v`, `[u, v] = z`, `z` central, and the symmetric form with
`B(t, z) = B(u, v) = 1` and `0` on the other pairs of basis vectors. The algebra is plane-closed and
the form is invariant and nondegenerate, but `[t, [t, u]] = u` and the dimension is four. In
characteristic three take the trace-zero `3 × 3` matrices modulo the scalar matrices with the trace
form. -/
theorem planeClosed_iff_of_invariantForm (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (B : L →ₗ[K] L →ₗ[K] K) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hinv : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆) :
    PlaneClosed K L ↔
      (∀ X Y Z : L, ⁅X, ⁅Y, Z⁆⁆ = 0) ∨ ∃ α β : K, IsThreeDimensionalSimple K L α β := by
  rw [planeClosed_iff_classification h3]
  -- if `t` acts on `m` and `m` commutes with a complement `M` of `t`, then `[t, m] = 0`
  have key : ∀ {t : L} {M : Submodule K L}, IsCompl (K ∙ t) M → ∀ m : L, (∀ m' ∈ M, ⁅m, m'⁆ = 0) →
      ⁅t, m⁆ = 0 := by
    intro t M hM m hm
    apply hB
    intro y
    obtain ⟨a, m', hm', rfl⟩ := exists_decomposition hM y
    have e1 : B ⁅t, m⁆ t = 0 := by rw [hinv, lie_self, map_zero, neg_zero]
    have e2 : B ⁅t, m⁆ m' = 0 := by
      rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, hm m' hm', map_zero, neg_zero, neg_zero]
    rw [map_add, map_smul, e1, e2, smul_zero, add_zero]
  -- an abelian algebra is in the first class
  have hab : ∀ {t : L} {M : Submodule K L}, IsCompl (K ∙ t) M → (∀ m ∈ M, ⁅t, m⁆ = 0) →
      (∀ m ∈ M, ∀ m' ∈ M, ⁅m, m'⁆ = 0) → ∀ X Y Z : L, ⁅X, ⁅Y, Z⁆⁆ = 0 := by
    intro t M hM h1 h2 X Y Z
    obtain ⟨a, m, hm, rfl⟩ := exists_decomposition hM Y
    obtain ⟨b, m', hm', rfl⟩ := exists_decomposition hM Z
    have e : ⁅m, t⁆ = 0 := by rw [← lie_skew, h1 m hm, neg_zero]
    simp [h1 m' hm', h2 m hm m' hm', e]
  constructor
  · rintro (h | ⟨t, V, p, q, h⟩ | ⟨t, V, Z, h⟩ | h)
    · exact Or.inl h
    · exact Or.inl (hab h.isCompl (fun m hm => key h.isCompl m (h.abelian m hm)) h.abelian)
    · have hZ0 : ∀ z ∈ Z, z = 0 := by
        intro z hz
        have e := key h.isCompl z fun m hm => by rw [← lie_skew, h.central m hm z hz, neg_zero]
        rw [h.two z hz] at e
        exact (smul_eq_zero.mp e).resolve_left h2
      have hVab : ∀ m ∈ V ⊔ Z, ∀ m' ∈ V ⊔ Z, ⁅m, m'⁆ = 0 := by
        intro m hm m' hm'
        obtain ⟨v, hv, z, hz, rfl⟩ := mem_sup.mp hm
        obtain ⟨v', hv', z', hz', rfl⟩ := mem_sup.mp hm'
        rw [hZ0 z hz, hZ0 z' hz', add_zero, add_zero]
        exact hZ0 _ (h.lie_mem v hv v' hv')
      exact Or.inl (hab h.isCompl (fun m hm => key h.isCompl m (hVab m hm)) hVab)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))

end InvariantForm

end D5.S3.Algebra.PlaneClosedLie.Classification
