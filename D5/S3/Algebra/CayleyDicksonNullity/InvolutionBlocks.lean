/- GID: D5/S3/Algebra/CayleyDicksonNullity/InvolutionBlocks
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/InvolutionBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dimension of the solution space of any linear system coupled along an involution. -/

/-
admission_basis: escape-witness
two_mul_finrank_eq_card: content.  escape_witness: restriction to the two coordinates of every
  two-element orbit is a linear bijection from the solution space onto the product of the solution
  spaces of the two-by-two blocks, and the dimension of a block depends on its orbit alone.
Consumers: the rank and singular-value modules of this directory.
Direct frozen dependencies: none.
-/

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Systems coupled along an involution

Let `τ` be an involution without fixed points on a finite index set.  A linear system whose equation
at `k` involves only the coordinates `k` and `τ k` splits into two-by-two blocks.  A block has only
the zero solution when its determinant is nonzero, a line of solutions when the determinant is zero
and some coefficient is not, and a plane of solutions when all four coefficients are zero.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks

variable {F : Type*} [Field F]

/-- The dimension of the solution space of one block. -/
private theorem block_dim (a b c d : F) (W : Submodule F (F × F))
    (hW : ∀ p, p ∈ W ↔ a * p.1 + b * p.2 = 0 ∧ d * p.2 + c * p.1 = 0) [Decidable (a * d = b * c)]
    [Decidable (a = 0 ∧ b = 0 ∧ d = 0 ∧ c = 0)] :
    Module.finrank F W = (if a * d = b * c then 1 else 0) +
      (if a = 0 ∧ b = 0 ∧ d = 0 ∧ c = 0 then 1 else 0) := by
  by_cases h0 : a = 0 ∧ b = 0 ∧ d = 0 ∧ c = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
    have hT : W = ⊤ := by ext p; simp [hW]
    have h2 : Module.finrank F W = 2 := by
      rw [hT, finrank_top, Module.finrank_prod, Module.finrank_self]
    rw [h2]; simp
  by_cases hdet : a * d = b * c
  · rw [ite_eq_left hdet, ite_eq_right h0]
    have key : ∀ v : F × F, v ≠ 0 → v ∈ W → (∀ p ∈ W, ∃ t : F, t • v = p) →
        Module.finrank F W = 1 := by
      intro v hv hvW hs
      have : W = Submodule.span F {v} := by
        apply le_antisymm
        · intro p hp; exact Submodule.mem_span_singleton.2 (hs p hp)
        · rw [Submodule.span_singleton_le_iff_mem]; exact hvW
      rw [this, finrank_span_singleton hv]
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha hb
        by_cases hd : d = 0
        · subst hd
          have hc : c ≠ 0 := fun h => h0 ⟨rfl, rfl, rfl, h⟩
          refine key (0, 1) (by simp) ((hW _).2 (by simp)) fun p hp => ⟨p.2, ?_⟩
          have := ((hW p).1 hp).2
          have : p.1 = 0 := by simpa [hc] using this
          ext <;> simp [this]
        · refine key (d, -c) (by simp [hd]) ((hW _).2 (by constructor <;> ring))
            fun p hp => ⟨p.1 / d, ?_⟩
          have := ((hW p).1 hp).2
          ext
          · simp; field_simp
          · simp; field_simp; linear_combination -this
      · refine key (b, -a) (by simp [hb]) ((hW _).2 ⟨by ring, by linear_combination -hdet⟩)
          fun p hp => ⟨p.1 / b, ?_⟩
        have := ((hW p).1 hp).1
        ext
        · simp; field_simp
        · simp; field_simp; linear_combination -this
    · refine key (-b, a) (by simp [ha]) ((hW _).2 ⟨by ring, by linear_combination hdet⟩)
          fun p hp => ⟨p.2 / a, ?_⟩
      have := ((hW p).1 hp).1
      ext
      · simp; field_simp; linear_combination -this
      · simp; field_simp
  · rw [ite_eq_right hdet, ite_eq_right h0]
    have : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro p hp
      obtain ⟨e1, e2⟩ := (hW p).1 hp
      have hd : a * d - b * c ≠ 0 := sub_ne_zero.2 hdet
      have h1 : (a * d - b * c) * p.1 = 0 := by linear_combination d * e1 - b * e2
      have h2 : (a * d - b * c) * p.2 = 0 := by linear_combination a * e2 - c * e1
      ext
      · exact (mul_eq_zero.1 h1).resolve_left hd
      · exact (mul_eq_zero.1 h2).resolve_left hd
    simp [this]

/-- Let `τ` be an involution without fixed points on a finite set, and let `A, B` be arbitrary
coefficients.  Twice the dimension of the space of solutions of the equations
`A k * x k + B k * x (τ k) = 0` is the number of indices `k` with `A k * A (τ k) = B k * B (τ k)`
plus the number of indices `k` with `A k = B k = A (τ k) = B (τ k) = 0`. -/
theorem two_mul_finrank_eq_card {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module F V]
    (φ : V ≃ₗ[F] (ι → F)) (τ : ι → ι)
    (h1 : ∀ k, τ (τ k) = k) (h2 : ∀ k, τ k ≠ k) (A B : ι → F)
    (K : Submodule F V) [DecidablePred fun k => A k * A (τ k) = B k * B (τ k)]
    [DecidablePred fun k => A k = 0 ∧ B k = 0 ∧ A (τ k) = 0 ∧ B (τ k) = 0]
    (hK : ∀ x, x ∈ K ↔ ∀ k, A k * φ x k + B k * φ x (τ k) = 0) :
    2 * Module.finrank F K = (Finset.univ.filter fun k => A k * A (τ k) = B k * B (τ k)).card +
      (Finset.univ.filter fun k => A k = 0 ∧ B k = 0 ∧ A (τ k) = 0 ∧ B (τ k) = 0).card := by
  classical
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let S := {k : ι // k < τ k}
  let W : ι → Submodule F (F × F) := fun k =>
    { carrier := {p | A k * p.1 + B k * p.2 = 0 ∧ A (τ k) * p.2 + B (τ k) * p.1 = 0}
      add_mem' := by
        rintro p q ⟨h, h'⟩ ⟨h3, h4⟩
        exact ⟨by simp only [Prod.fst_add, Prod.snd_add]; linear_combination h + h3,
          by simp only [Prod.fst_add, Prod.snd_add]; linear_combination h' + h4⟩
      zero_mem' := by simp
      smul_mem' := by
        rintro c p ⟨h, h'⟩
        exact ⟨by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination c * h,
          by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination c * h'⟩ }
  have hW : ∀ k p, p ∈ W k ↔ A k * p.1 + B k * p.2 = 0 ∧ A (τ k) * p.2 + B (τ k) * p.1 = 0 :=
    fun _ _ => Iff.rfl
  let R : K →ₗ[F] ((k : S) → W k.1) := LinearMap.pi fun k =>
    LinearMap.codRestrict (W k.1)
      (((LinearMap.proj k.1).comp (φ.toLinearMap.comp K.subtype)).prod
        ((LinearMap.proj (τ k.1)).comp (φ.toLinearMap.comp K.subtype)))
      (fun x => (hW _ _).2 ⟨(hK x.1).1 x.2 k.1, by simpa [h1] using (hK x.1).1 x.2 (τ k.1)⟩)
  have hR : ∀ (x : K) (k : S), (R x k).1 = (φ x.1 k.1, φ x.1 (τ k.1)) := fun _ _ => rfl
  have hR1 : Function.Injective R := by
    intro x y hxy
    apply Subtype.ext; apply φ.injective; funext k
    rcases lt_or_gt_of_ne (h2 k) with h | h
    · have := congrArg Subtype.val (congrFun hxy ⟨τ k, by rwa [h1]⟩)
      rw [hR, hR] at this
      simpa [h1] using congrArg Prod.snd this
    · have := congrArg Subtype.val (congrFun hxy ⟨k, h⟩)
      rw [hR, hR] at this
      exact congrArg Prod.fst this
  have hR2 : Function.Surjective R := by
    intro y
    let x : ι → F := fun k => if h : k < τ k then (y ⟨k, h⟩).1.1 else
      if h : τ k < τ (τ k) then (y ⟨τ k, h⟩).1.2 else 0
    have ex : ∀ k (h : k < τ k), x k = (y ⟨k, h⟩).1.1 ∧ x (τ k) = (y ⟨k, h⟩).1.2 := by
      intro k h
      refine ⟨by simp only [x, h, ↓reduceDIte], ?_⟩
      have h3 : ¬ τ k < τ (τ k) := by rw [h1]; exact h.not_gt
      have h4 : ∀ l (hl : l = k) (hh : l < τ l), (y ⟨l, hh⟩).1.2 = (y ⟨k, h⟩).1.2 := by
        rintro l rfl hh; rfl
      have h5 : τ (τ k) < τ (τ (τ k)) := by simpa only [h1] using h
      simp only [x, h3, h5, ↓reduceDIte]
      exact h4 _ (h1 k) _
    refine ⟨⟨φ.symm x, (hK _).2 fun k => ?_⟩, ?_⟩
    · rw [φ.apply_symm_apply]
      rcases lt_or_gt_of_ne (h2 k) with h | h
      · have h' : τ k < τ (τ k) := by rwa [h1]
        have e := ex _ h'
        have := ((hW _ _).1 (y ⟨τ k, h'⟩).2).2
        rw [← e.1, ← e.2] at this
        simpa only [h1] using this
      · have e := ex _ h
        have := ((hW _ _).1 (y ⟨k, h⟩).2).1
        rwa [← e.1, ← e.2] at this
    · funext k
      apply Subtype.ext
      rw [hR]
      change (φ (φ.symm x) k.1, φ (φ.symm x) (τ k.1)) = _
      rw [φ.apply_symm_apply, (ex k.1 k.2).1, (ex k.1 k.2).2]
  have hfr : Module.finrank F K = ∑ k : S, Module.finrank F (W k.1) := by
    rw [(LinearEquiv.ofBijective R ⟨hR1, hR2⟩).finrank_eq, Module.finrank_pi_fintype]
  let f : ι → ℕ := fun k => (if A k * A (τ k) = B k * B (τ k) then 1 else 0) +
      (if A k = 0 ∧ B k = 0 ∧ A (τ k) = 0 ∧ B (τ k) = 0 then 1 else 0)
  have hf : ∀ k, Module.finrank F (W k) = f k := fun k =>
    block_dim (A k) (B k) (B (τ k)) (A (τ k)) (W k) (hW k)
  have hfτ : ∀ k, f (τ k) = f k := by
    intro k
    have p1 : (A (τ k) * A (τ (τ k)) = B (τ k) * B (τ (τ k))) ↔
        A k * A (τ k) = B k * B (τ k) := by
      rw [h1, mul_comm, mul_comm (B (τ k))]
    have p2 : (A (τ k) = 0 ∧ B (τ k) = 0 ∧ A (τ (τ k)) = 0 ∧ B (τ (τ k)) = 0) ↔
        A k = 0 ∧ B k = 0 ∧ A (τ k) = 0 ∧ B (τ k) = 0 := by rw [h1]; tauto
    simp only [f, p1, p2]
  have hsum : ∑ k, f k = 2 * ∑ k : S, f k.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k < τ k) f, two_mul]
    have e1 : ∑ k ∈ Finset.univ.filter (fun k => k < τ k), f k = ∑ k : S, f k.1 :=
      Finset.sum_subtype _ (by simp) f
    have e2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < τ k), f k =
        ∑ k ∈ Finset.univ.filter (fun k => k < τ k), f k := by
      refine Finset.sum_nbij' τ τ ?_ ?_ (fun k _ => h1 k) (fun k _ => h1 k)
        (fun k _ => (hfτ k).symm)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [h1]; exact lt_of_le_of_ne (not_lt.1 hk) (h2 k)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [h1]; exact hk.not_gt
    rw [e2, e1]
  rw [hfr, Finset.sum_congr rfl fun k _ => hf k.1, ← hsum, Finset.sum_add_distrib,
    Finset.card_filter, Finset.card_filter]

end D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks
