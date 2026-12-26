/- GID: D5/S3/LatticeGauge/KleinGrid/ChiralIndex
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/ChiralIndex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Index of operators that anticommute with a parity, on bipartite graphs and grids. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import D5.S3.LatticeGauge.KleinGrid.TorusModes

/-!
# The index of a hopping operator on a bipartite graph

Let `D` anticommute with a parity `P`, so that `D` exchanges the eigenspaces `V₊` and `V₋` of `P`.
The index `dim ker - dim coker` of the map `D : V₊ → V₋` is Mathlib's `LinearMap.index`, and by
`LinearMap.index_eq_of_finiteDimensional` it is `dim V₊ - dim V₋`, so it does not depend on `D`.
If `P² = 1`, the space splits into the generalised kernel of
`D` and a complement on which `D` is invertible. Conjugation by `D` shows that `P` has trace zero on
the complement, so the index is the trace of `P` on the generalised kernel. For a normal `D` the
generalised kernel is the kernel.

For a hopping operator on a bipartite multigraph, `P` is `+1` on the black and `-1` on the white
vertices, and the index is the difference of the numbers of black and white vertices. Counting edge
ends expresses this difference by the deviations of the vertex degrees from four. All vertices of
the grids on the Klein bottle and on the torus have degree four, and their index is zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate
open scoped Real

namespace D5.S3.LatticeGauge.KleinGrid.ChiralIndex

open HoppingOperator GaugeForm WeightClasses KleinZeroModes TorusModes
open private sgn_add_one sgn_sub_one sgn_add_even from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private exists_klein_weight exists_torus_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private pow_sign klein_singular_iff from D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open private torus_singular_iff from D5.S3.LatticeGauge.KleinGrid.TorusModes

section Index

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma map_eigenspace_le {D P : Module.End K V} (h : D * P = -(P * D)) {x : V}
    (hx : x ∈ P.eigenspace 1) : D x ∈ P.eigenspace (-1) := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have := LinearMap.congr_fun h x
  simp only [Module.End.mul_apply, LinearMap.neg_apply, hx, one_smul] at this
  rw [neg_smul, one_smul, eq_comm, neg_eq_iff_eq_neg]; exact this

/-- The map `D : V₊ → V₋` between the eigenspaces of `P` for `1` and `-1`, for `D P = -P D`. -/
def plusToMinus (D P : Module.End K V) (h : D * P = -(P * D)) :
    P.eigenspace 1 →ₗ[K] P.eigenspace (-1) :=
  D.restrict fun _ hx => map_eigenspace_le h hx

private lemma trace_of_isCompl [FiniteDimensional K V] (f : Module.End K V) {A B : Submodule K V}
    (hAB : IsCompl A B) (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    LinearMap.trace K V f =
      LinearMap.trace K A (f.restrict hA) + LinearMap.trace K B (f.restrict hB) := by
  classical
  have hint : DirectSum.IsInternal fun b : Bool => if b then A else B := by
    rw [DirectSum.isInternal_submodule_iff_isCompl (i := true) (j := false) _ (by decide)
      (by ext b; cases b <;> simp)]
    simpa using hAB
  have hf : ∀ b : Bool, Set.MapsTo f (if b then A else B : Submodule K V)
      (if b then A else B : Submodule K V) := by
    intro b; cases b
    · exact hB
    · exact hA
  rw [LinearMap.trace_eq_sum_trace_restrict hint hf, Fintype.sum_bool]
  rfl

private lemma trace_restrict_smul [FiniteDimensional K V] (f : Module.End K V) {A : Submodule K V}
    (hA : ∀ x ∈ A, f x ∈ A) (c : K) (hc : ∀ x ∈ A, f x = c • x) :
    LinearMap.trace K A (f.restrict hA) = c * Module.finrank K A := by
  have : f.restrict hA = c • (LinearMap.id : A →ₗ[K] A) := by
    ext x; exact hc x x.2
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]

private lemma isCompl_involution (h2 : (2 : K) ≠ 0) {P : Module.End K V} (hP : P * P = 1) :
    IsCompl (P.eigenspace 1) (P.eigenspace (-1)) := by
  have hPP : ∀ x, P (P x) = x := fun x => LinearMap.congr_fun hP x
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
  constructor
  · intro x h1 h3
    rw [Module.End.mem_eigenspace_iff] at h1 h3
    rw [h1, one_smul, neg_smul, one_smul] at h3
    have : (2 : K) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h3]; simp
    exact (smul_eq_zero.mp this).resolve_left h2
  · intro x _
    have e : x = (2 : K)⁻¹ • (x + P x) + (2 : K)⁻¹ • (x - P x) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul K, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [Module.End.mem_eigenspace_iff, map_add, hPP, one_smul, add_comm]
    · rw [Module.End.mem_eigenspace_iff, map_sub, hPP]; module

private lemma trace_involution [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) {P : Module.End K V}
    (hP : P * P = 1) : LinearMap.trace K V P =
      Module.finrank K (P.eigenspace 1) - Module.finrank K (P.eigenspace (-1)) := by
  have e : ∀ (c : K), ∀ x ∈ P.eigenspace c, P x ∈ P.eigenspace c := fun c x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hx, map_smul, hx]
  rw [trace_of_isCompl P (isCompl_involution h2 hP) (e 1) (e (-1)),
    trace_restrict_smul P (e 1) 1 (fun x hx => Module.End.mem_eigenspace_iff.mp hx),
    trace_restrict_smul P (e (-1)) (-1) (fun x hx => Module.End.mem_eigenspace_iff.mp hx)]
  ring

private lemma anticomm_pow {D P : Module.End K V} (h : D * P = -(P * D)) (j : ℕ) :
    D ^ j * P = (-1) ^ j * (P * D ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, pow_succ', ← mul_assoc, ← mul_assoc]
    have hc : D * (-1) ^ j = (-1) ^ j * D := ((Commute.neg_one_right D).pow_right j).eq
    rw [hc, mul_assoc ((-1) ^ j) D P, h, mul_neg, ← mul_assoc, neg_one_mul, neg_mul, neg_mul]
    simp only [mul_assoc]

private lemma pow_sign_apply (j : ℕ) (x : V) :
    ((-1 : Module.End K V) ^ j) x = x ∨ ((-1 : Module.End K V) ^ j) x = -x := by
  rcases neg_one_pow_eq_or (Module.End K V) j with e | e <;> rw [e] <;> simp

private lemma map_iSup_ker {D P : Module.End K V} (h : D * P = -(P * D)) :
    ∀ x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j), P x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j) := by
  intro x hx
  have hle : (⨆ j : ℕ, LinearMap.ker (D ^ j)) ≤ (⨆ j : ℕ, LinearMap.ker (D ^ j)).comap P := by
    refine iSup_le fun j y hy => ?_
    rw [Submodule.mem_comap]
    refine Submodule.mem_iSup_of_mem j ?_
    rw [LinearMap.mem_ker] at hy ⊢
    have := LinearMap.congr_fun (anticomm_pow h j) y
    simp only [Module.End.mul_apply, hy, map_zero] at this
    exact this
  exact hle hx

private lemma map_iInf_range {D P : Module.End K V} (h : D * P = -(P * D)) :
    ∀ x ∈ ⨅ j : ℕ, LinearMap.range (D ^ j), P x ∈ ⨅ j : ℕ, LinearMap.range (D ^ j) := by
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro j
  obtain ⟨y, rfl⟩ := hx j
  have := LinearMap.congr_fun (anticomm_pow h j) (P y)
  have h3 := LinearMap.congr_fun (anticomm_pow h j) y
  simp only [Module.End.mul_apply] at h3
  rcases pow_sign_apply (K := K) j (P ((D ^ j) y)) with e | e
  · rw [e] at h3; exact ⟨P y, h3⟩
  · rw [e] at h3; exact ⟨-P y, by rw [map_neg, h3, neg_neg]⟩

private lemma trace_generalised_kernel [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    (D P : Module.End K V) (hP : P * P = 1) (h : D * P = -(P * D)) :
    ∃ hN : ∀ x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j), P x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j),
      LinearMap.trace K _ (P.restrict hN) =
        (Module.finrank K (P.eigenspace 1) : K) - Module.finrank K (P.eigenspace (-1)) := by
  refine ⟨map_iSup_ker h, ?_⟩
  have hc := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow D
  have hDR : ∀ x ∈ ⨅ j : ℕ, LinearMap.range (D ^ j), D x ∈ ⨅ j : ℕ, LinearMap.range (D ^ j) := by
    intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro j
    obtain ⟨y, rfl⟩ := hx j
    exact ⟨D y, by rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']⟩
  have hinj : Function.Injective (D.restrict hDR) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    have h1 : D x = 0 := congrArg Subtype.val h0
    apply Subtype.ext
    refine (Submodule.disjoint_def.mp hc.disjoint) x ?_ hx
    exact Submodule.mem_iSup_of_mem 1 (by rw [pow_one, LinearMap.mem_ker, h1])
  have hR : LinearMap.trace K _ (P.restrict (map_iInf_range h)) = 0 := by
    let E := LinearEquiv.ofInjectiveEndo (D.restrict hDR) hinj
    have hE : ∀ x, E x = D.restrict hDR x := fun x => rfl
    have e1 : E.conj (P.restrict (map_iInf_range h)) = -(P.restrict (map_iInf_range h)) := by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := E.surjective x
      rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, LinearMap.neg_apply, hE, hE]
      apply Subtype.ext
      exact LinearMap.congr_fun h (y : V)
    have e2 := LinearMap.trace_conj' (P.restrict (map_iInf_range h)) E
    rw [e1, map_neg] at e2
    have e3 : (2 : K) * LinearMap.trace K _ (P.restrict (map_iInf_range h)) = 0 := by
      linear_combination -e2
    exact (mul_eq_zero.mp e3).resolve_left h2
  have := trace_of_isCompl P hc (map_iSup_ker h) (map_iInf_range h)
  rw [hR, add_zero, trace_involution h2 hP] at this
  exact this.symm

private lemma trace_restrict_congr (P : Module.End K V) {A B : Submodule K V} (hAB : A = B)
    (hA : ∀ x ∈ A, P x ∈ A) (hB : ∀ x ∈ B, P x ∈ B) :
    LinearMap.trace K A (P.restrict hA) = LinearMap.trace K B (P.restrict hB) := by
  subst hAB; rfl

private lemma trace_kernel [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (D P : Module.End K V)
    (hP : P * P = 1) (h : D * P = -(P * D)) (hD : LinearMap.ker D = LinearMap.ker (D ^ 2)) :
    ∃ hN : ∀ x ∈ LinearMap.ker D, P x ∈ LinearMap.ker D,
      LinearMap.trace K _ (P.restrict hN) =
        (Module.finrank K (P.eigenspace 1) : K) - Module.finrank K (P.eigenspace (-1)) := by
  have hker : ⨆ j : ℕ, LinearMap.ker (D ^ j) = LinearMap.ker D := by
    have hj : ∀ j : ℕ, LinearMap.ker (D ^ j) ≤ LinearMap.ker D := by
      intro j
      induction j with
      | zero => intro x hx; rw [LinearMap.mem_ker] at hx ⊢; simp at hx; simp [hx]
      | succ j ih =>
        intro x hx
        have h1 : D x ∈ LinearMap.ker (D ^ j) := by
          rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ]; exact hx
        have h3 : x ∈ LinearMap.ker (D ^ 2) := by
          rw [LinearMap.mem_ker, pow_two, Module.End.mul_apply]; exact ih h1
        rwa [← hD] at h3
    exact le_antisymm (iSup_le hj) (le_iSup_of_le 1 (by rw [pow_one]))
  obtain ⟨h1, h3⟩ := trace_generalised_kernel h2 D P hP h
  have hN : ∀ x ∈ LinearMap.ker D, P x ∈ LinearMap.ker D := by rwa [hker] at h1
  exact ⟨hN, by rw [← h3]; exact trace_restrict_congr P hker.symm hN h1⟩

/-- **Index of an odd operator.** Let `D P = -P D` on a finite-dimensional space `V` with
eigenspaces `V₊` and `V₋` of `P` for `1` and `-1`. The index `dim ker - dim coker` of the map
`D : V₊ → V₋` is `dim V₊ - dim V₋`. If `P² = 1` and the characteristic is not `2`, this number is
also the trace of `P` on the generalised kernel `⋃ⱼ ker Dʲ`, and it is the trace of `P` on `ker D`
whenever `ker D = ker D²`. -/
theorem index_odd_operator [FiniteDimensional K V] (D P : Module.End K V) (h : D * P = -(P * D)) :
    (plusToMinus D P h).index =
      (Module.finrank K (P.eigenspace 1) : ℤ) - Module.finrank K (P.eigenspace (-1)) ∧
    ((2 : K) ≠ 0 → P * P = 1 →
      (∃ hN : ∀ x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j), P x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j),
        LinearMap.trace K _ (P.restrict hN) = ((plusToMinus D P h).index : K)) ∧
      (LinearMap.ker D = LinearMap.ker (D ^ 2) →
        ∃ hN : ∀ x ∈ LinearMap.ker D, P x ∈ LinearMap.ker D,
          LinearMap.trace K _ (P.restrict hN) = ((plusToMinus D P h).index : K))) := by
  refine ⟨LinearMap.index_eq_of_finiteDimensional, fun h2 hP => ?_⟩
  rw [LinearMap.index_eq_of_finiteDimensional]
  push_cast
  exact ⟨trace_generalised_kernel h2 D P hP h, trace_kernel h2 D P hP h⟩

private lemma ker_eq_ker_sq_of_normal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (D : V →ₗ[ℂ] V) (hD : D.adjoint * D = D * D.adjoint) :
    LinearMap.ker D = LinearMap.ker (D ^ 2) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_two, Module.End.mul_apply, hx, map_zero]
  · intro x hx
    rw [LinearMap.mem_ker, pow_two, Module.End.mul_apply] at hx
    have h1 : D.adjoint (D x) = 0 := by
      have h3 := LinearMap.congr_fun hD (D x)
      rw [Module.End.mul_apply, Module.End.mul_apply, hx, map_zero] at h3
      rw [← inner_self_eq_zero (𝕜 := ℂ), LinearMap.adjoint_inner_right, ← h3, inner_zero_left]
    rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := ℂ), ← LinearMap.adjoint_inner_left, h1,
      inner_zero_left]

/-- **Normal operators.** Let `D` be a normal operator on a finite-dimensional complex inner product
space, for instance a Hermitian one, and let `P² = 1` and `D P = -P D`. The trace of `P` on `ker D`
is the index `dim ker - dim coker` of the map `D : V₊ → V₋`. -/
theorem index_normal_operator {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (D P : Module.End ℂ V)
    (hD : LinearMap.adjoint D * D = D * LinearMap.adjoint D) (hP : P * P = 1)
    (h : D * P = -(P * D)) :
    ∃ hN : ∀ x ∈ LinearMap.ker D, P x ∈ LinearMap.ker D,
      LinearMap.trace ℂ _ (P.restrict hN) = ((plusToMinus D P h).index : ℂ) :=
  ((index_odd_operator D P h).2 two_ne_zero hP).2 (ker_eq_ker_sq_of_normal D hD)

end Index

section GraphIndex

/-- The number of edge ends at `p` in the multigraph with edges `e` from `src e` to `tgt e`. -/
def edgeDegree {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V) (p : V) : ℕ :=
  (univ.filter fun e => src e = p).card + (univ.filter fun e => tgt e = p).card

private lemma four_mul_colour_difference {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (c : V → Bool) (hc : ∀ e, c (src e) ≠ c (tgt e)) :
    4 * (((univ.filter fun p => c p = true).card : ℤ) - (univ.filter fun p => c p = false).card) =
      (∑ p ∈ univ.filter (fun p => c p = true), (4 - (edgeDegree src tgt p : ℤ))) -
        ∑ p ∈ univ.filter (fun p => c p = false), (4 - (edgeDegree src tgt p : ℤ)) := by
  have hdeg : ∀ b : Bool, ∑ p ∈ univ.filter (fun p => c p = b), edgeDegree src tgt p =
      Fintype.card E := by
    classical
    intro b
    unfold edgeDegree
    rw [sum_add_distrib]
    have h1 : ∀ f : E → V, ∑ p ∈ univ.filter (fun p => c p = b),
      (univ.filter fun e => f e = p).card =
        (univ.filter fun e => c (f e) = b).card := by
      intro f
      rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter fun p => c p = b)
        (fun e he => by simpa using he)]
      refine sum_congr rfl fun p hp => ?_
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨fun h => ⟨h ▸ hp, h⟩, fun h => h.2⟩
    rw [h1, h1, ← card_univ, ← card_union_of_disjoint]
    · congr 1
      ext e
      have := hc e
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases h2 : c (src e) <;> cases h3 : c (tgt e) <;> cases b <;> simp_all
    · rw [disjoint_filter]
      intro e _ h2 h3
      exact hc e (h2.trans h3.symm)
  have h1 := hdeg true
  have h2 := hdeg false
  rw [sum_sub_distrib, sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2, sum_const,
    sum_const]
  simp only [nsmul_eq_mul]
  ring

/-- The operator hopping along the edges, with arbitrary independent weights in the two directions.
-/
def graphHop {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V) (w w' : E → ℂ) :
    Module.End ℂ (V → ℂ) where
  toFun ψ p := (∑ e ∈ univ.filter fun e => src e = p, w e * ψ (tgt e)) +
    ∑ e ∈ univ.filter fun e => tgt e = p, w' e * ψ (src e)
  map_add' f g := by
    ext p; simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring
  map_smul' a f := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    congr 1 <;> exact sum_congr rfl fun e _ => by ring

/-- `+1` on the colour `true`, `-1` on the colour `false`. -/
def colourParity {V : Type*} (c : V → Bool) : Module.End ℂ (V → ℂ) where
  toFun ψ p := (if c p then 1 else -1) * ψ p
  map_add' f g := by ext p; simp only [Pi.add_apply]; ring
  map_smul' a f := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma finrank_supported {V : Type*} [Fintype V] (c : V → Bool) (b : Bool) :
    Module.finrank ℂ ((colourParity c).eigenspace (if b then 1 else -1)) =
      (univ.filter fun p => c p = b).card := by
  classical
  let L : (colourParity c).eigenspace (if b then 1 else -1) ≃ₗ[ℂ] ({p // c p = b} → ℂ) :=
    { toFun := fun ψ p => (ψ : V → ℂ) p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun φ => ⟨fun p => if h : c p = b then φ ⟨p, h⟩ else 0, by
        rw [Module.End.mem_eigenspace_iff]
        ext p
        simp only [colourParity, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
        by_cases h : c p = b
        · have h1 : (if c p = true then (1 : ℂ) else -1) = if b = true then 1 else -1 := by rw [h]
          rw [h1]
        · simp [h]⟩
      left_inv := fun ψ => by
        apply Subtype.ext
        ext p
        have h1 := congrFun (Module.End.mem_eigenspace_iff.mp ψ.2) p
        simp only [colourParity, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at h1
        by_cases h : c p = b
        · simp [h]
        · simp only [h, dite_false]
          have h2 : (if c p = true then (1 : ℂ) else -1) = -if b = true then 1 else -1 := by
            cases h3 : c p <;> cases b <;> first | (exact absurd h3 h) | norm_num
          have h4 : (if b = true then (1 : ℂ) else -1) * (if b = true then (1 : ℂ) else -1) =
            1 := by
            cases b <;> norm_num
          rw [h2] at h1
          linear_combination (1 / 2 : ℂ) * (if b = true then (1 : ℂ) else -1) * h1 +
            (ψ : V → ℂ) p * h4
      right_inv := fun φ => by
        ext ⟨p, h⟩
        simp [h] }
  rw [L.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- **Index of a bipartite graph.** Let a finite multigraph be properly 2-coloured by `c`, with
colour classes `B` and `W`, and give its directed edges arbitrary complex weights. The hopping
operator `H` anticommutes with the colour parity, and the index of the map `H : V₊ → V₋` between the
functions on `B` and the functions on `W` is `|B| - |W|`. It is also a signed count of the defects
of the degree: `4 (|B| - |W|) = ∑_B (4 - deg) - ∑_W (4 - deg)`. In particular it vanishes if all
degrees are `4`. -/
theorem graph_index {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (c : V → Bool) (hc : ∀ e, c (src e) ≠ c (tgt e)) (w w' : E → ℂ) :
    graphHop src tgt w w' * colourParity c = -(colourParity c * graphHop src tgt w w') ∧
    ∀ h : graphHop src tgt w w' * colourParity c = -(colourParity c * graphHop src tgt w w'),
      (plusToMinus _ _ h).index =
        ((univ.filter fun p => c p = true).card : ℤ) - (univ.filter fun p => c p = false).card ∧
      4 * (plusToMinus _ _ h).index =
        (∑ p ∈ univ.filter (fun p => c p = true), (4 - (edgeDegree src tgt p : ℤ))) -
          ∑ p ∈ univ.filter (fun p => c p = false), (4 - (edgeDegree src tgt p : ℤ)) := by
  have h : graphHop src tgt w w' * colourParity c = -(colourParity c * graphHop src tgt w w') := by
    apply LinearMap.ext
    intro ψ
    ext p
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, graphHop, colourParity,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_add, neg_add, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun e he => ?_
      have h1 := hc e
      rw [(mem_filter.mp he).2] at h1
      cases h2 : c p <;> cases h3 : c (tgt e) <;> simp_all
    · refine sum_congr rfl fun e he => ?_
      have h1 := hc e
      rw [(mem_filter.mp he).2] at h1
      cases h2 : c p <;> cases h3 : c (src e) <;> simp_all
  have key : (plusToMinus _ _ h).index =
      ((univ.filter fun p => c p = true).card : ℤ) - (univ.filter fun p => c p = false).card := by
    rw [LinearMap.index_eq_of_finiteDimensional]
    have h1 : Module.finrank ℂ ((colourParity c).eigenspace 1) =
        (univ.filter fun p => c p = true).card := by
      simpa using finrank_supported c true
    have h2 : Module.finrank ℂ ((colourParity c).eigenspace (-1)) =
        (univ.filter fun p => c p = false).card := by
      simpa using finrank_supported c false
    rw [h1, h2]
  exact ⟨h, fun _ => ⟨key, key ▸ four_mul_colour_difference src tgt c hc⟩⟩

end GraphIndex

section GridIndex

variable {n m : ℕ}

/-- The checkerboard parity `(-1)^{u+v}` on the functions on `K_{n,m}`, for even `n` and `m`. -/
noncomputable def kleinParity (hn : Even n) (hm : Even m) : Module.End ℂ (kleinSpace n m 1 1) where
  toFun ψ := ⟨fun u v => (-1) ^ (u + v) * (ψ : ℤ → ℤ → ℂ) u v, by
    constructor
    · intro u v
      beta_reduce
      rw [ψ.2.1, show u + (n : ℤ) + v = u + v + n by ring, sgn_add_even hn]; ring
    · intro u v
      beta_reduce
      rw [ψ.2.2, show -u + (v + (m : ℤ)) = u + v + m + ((-2) * u) by ring,
        zpow_add₀ (by norm_num), sgn_add_even hm, zpow_mul]
      norm_num⟩
  map_add' f g := by
    apply Subtype.ext; ext u v; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c f := by
    apply Subtype.ext; ext u v
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The checkerboard parity `(-1)^{u+v}` on the functions on the torus, for even `n` and `m`. -/
noncomputable def torusParity (hn : Even n) (hm : Even m) : Module.End ℂ (torusSpace n m 1 1) where
  toFun ψ := ⟨fun u v => (-1) ^ (u + v) * (ψ : ℤ → ℤ → ℂ) u v, by
    constructor
    · intro u v
      beta_reduce
      rw [ψ.2.1, show u + (n : ℤ) + v = u + v + n by ring, sgn_add_even hn]; ring
    · intro u v
      beta_reduce
      rw [ψ.2.2, ← add_assoc, sgn_add_even hm]; ring⟩
  map_add' f g := by
    apply Subtype.ext; ext u v; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c f := by
    apply Subtype.ext; ext u v
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma hop_parity (a b f : ℤ → ℤ → ℂ) :
    hop a b (fun u v => (-1) ^ (u + v) * f u v) = -fun u v => (-1) ^ (u + v) * hop a b f u v := by
  ext u v
  simp only [hop, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
  rw [show u + 1 + v = u + v + 1 by ring, show u - 1 + v = u + v - 1 by ring,
    show u + (v + 1) = u + v + 1 by ring, show u + (v - 1) = u + v - 1 by ring, sgn_add_one,
    sgn_sub_one]
  ring

private lemma klein_anticomm (s : KleinWeight n m) (hn : Even n) (hm : Even m) :
    s.D * kleinParity hn hm = -(kleinParity hn hm * s.D) :=
  LinearMap.ext fun ψ => Subtype.ext (hop_parity s.hor s.ver ψ)

private lemma torus_anticomm (s : TorusWeight n m) (hn : Even n) (hm : Even m) :
    s.D * torusParity hn hm = -(torusParity hn hm * s.D) :=
  LinearMap.ext fun ψ => Subtype.ext (hop_parity s.hor s.ver ψ)

/-- An injective operator anticommuting with `P` forces `dim V₊ = dim V₋`. -/
private lemma finrank_eq_of_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (D P : Module.End ℂ V) (h : D * P = -(P * D))
    (hD : LinearMap.ker D = ⊥) :
    Module.finrank ℂ (P.eigenspace 1) = Module.finrank ℂ (P.eigenspace (-1)) := by
  have hinj : Function.Injective D := LinearMap.ker_eq_bot.mp hD
  have h' : D * (-P) = -((-P) * D) := by rw [mul_neg, neg_mul, h]
  have e : ∀ c : ℂ, (-P).eigenspace c = P.eigenspace (-c) := by
    intro c
    ext x
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, LinearMap.neg_apply, neg_smul,
      neg_eq_iff_eq_neg]
  apply le_antisymm
  · exact LinearMap.finrank_le_finrank_of_injective (f := plusToMinus D P h)
      fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy))
  · have := LinearMap.finrank_le_finrank_of_injective (f := plusToMinus D (-P) h')
      fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy))
    rwa [e, e, neg_neg] at this

private lemma exists_nonsingular_klein [NeZero n] [NeZero m] (hnm : Even (n * m)) :
    ∃ s : KleinFluxWeight n m, IsRealSign s.hor s.ver ∧ LinearMap.ker s.D = ⊥ := by
  have hsq : (-(-1 : ℂ) ^ (n / 2)) ^ 2 = 1 := by
    rcases pow_sign (n / 2) with e | e <;> rw [e] <;> norm_num
  obtain ⟨s, h1, -, h3⟩ := exists_klein_weight (n := n) (m := m) (S := signs) inferInstance
    (h := -(-1) ^ (n / 2)) (κ := 1) (sq_eq_one_iff.mp hsq)
    (by rw [hsq, hnm.neg_one_pow]) (Or.inl rfl)
  refine ⟨s, h3, ?_⟩
  by_contra hne
  have h4 := ((klein_singular_iff s hnm).mp hne).2.1
  rw [h1] at h4
  rcases pow_sign (n / 2) with e | e <;> rw [e] at h4 <;> norm_num at h4

private lemma exists_nonsingular_torus [NeZero n] [NeZero m] (hn : Even n) (hm : Even m) :
    ∃ s : TorusFluxWeight n m, LinearMap.ker s.D = ⊥ := by
  obtain ⟨s, h1, -, -⟩ := exists_torus_weight (n := n) (m := m) (S := signs) inferInstance
    (hn.mul_right m) (h := -(-1) ^ (n / 2)) (h' := 1)
    (by rcases pow_sign (n / 2) with e | e <;> rw [e] <;> simp [signs]) (Or.inl rfl)
  refine ⟨s, ?_⟩
  by_contra hne
  have h4 := ((torus_singular_iff s hn hm).mp hne).1
  rw [h1] at h4
  rcases pow_sign (n / 2) with e | e <;> rw [e] at h4 <;> norm_num at h4

/-- **Index on the two grids.** For even `n` and `m` and arbitrary edge weights the operator `D` on
`K_{n,m}` and the operator `D` on the `n × m` torus anticommute with the checkerboard parity, and
the map `D : V₊ → V₋` has index `0`: its kernel and its cokernel have the same dimension. -/
theorem grid_index [NeZero n] [NeZero m] (hn : Even n) (hm : Even m) :
    (∀ s : KleinWeight n m, s.D * kleinParity hn hm = -(kleinParity hn hm * s.D) ∧
      ∀ h : s.D * kleinParity hn hm = -(kleinParity hn hm * s.D),
        (plusToMinus s.D (kleinParity hn hm) h).index = 0) ∧
    ∀ s : TorusWeight n m, s.D * torusParity hn hm = -(torusParity hn hm * s.D) ∧
      ∀ h : s.D * torusParity hn hm = -(torusParity hn hm * s.D),
        (plusToMinus s.D (torusParity hn hm) h).index = 0 := by
  constructor
  · intro s
    refine ⟨klein_anticomm s hn hm, fun h => ?_⟩
    obtain ⟨r, -, hr⟩ := exists_nonsingular_klein (n := n) (m := m) (hn.mul_right m)
    have h1 := finrank_eq_of_injective _ _ (klein_anticomm r.toKleinWeight hn hm) hr
    rw [LinearMap.index_eq_of_finiteDimensional, h1, sub_self]
  · intro s
    refine ⟨torus_anticomm s hn hm, fun h => ?_⟩
    obtain ⟨r, hr⟩ := exists_nonsingular_torus (n := n) (m := m) hn hm
    have h1 := finrank_eq_of_injective _ _ (torus_anticomm r.toTorusWeight hn hm) hr
    rw [LinearMap.index_eq_of_finiteDimensional, h1, sub_self]

end GridIndex

end D5.S3.LatticeGauge.KleinGrid.ChiralIndex
