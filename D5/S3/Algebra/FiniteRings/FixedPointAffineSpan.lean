/- GID: D5/S3/Algebra/FiniteRings/FixedPointAffineSpan
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/FixedPointAffineSpan
   mirror-E: none(waiver:symbolic-fixed-point-span)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.PiTensorProduct.Basis]
   utility: none
   digest: Count, span, and products of coordinatewise affine maps with fixed points. -/

import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import D5.S3.Algebra.AxiswiseAffineIdempotents
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-! Fixed points and products of coordinatewise affine maps. -/

set_option autoImplicit false

namespace D5.S3.Algebra.FiniteRings.FixedPointAffineSpan

open AxiswiseAffineIdempotents Finset

variable {I K : Type*} [Field K]

/-- An axiswise affine transformation lies in the family when it fixes some input. -/
def hasFixedPoint (P : I → K × K) : Prop := ∃ c, act P c = c

private def good (p : K × K) : Prop := p.1 ≠ 1 ∨ p.2 = 0

private theorem hasFixedPoint_iff (P : I → K × K) :
    hasFixedPoint P ↔ ∀ i, good (P i) := by
  classical
  constructor
  · rintro ⟨c, h⟩ i
    by_cases ha : (P i).1 = 1
    · exact Or.inr (by simpa [act, ha] using congrFun h i)
    · exact Or.inl ha
  · intro h
    let c (i : I) := (P i).2 / (1 - (P i).1)
    refine ⟨c, funext fun i => ?_⟩
    rcases h i with ha | hb
    · have hden : 1 - (P i).1 ≠ 0 := sub_ne_zero.mpr ha.symm
      have he : c i * (1 - (P i).1) = (P i).2 := div_mul_cancel₀ _ hden
      change (P i).1 * c i + (P i).2 = c i
      linear_combination -he
    · simp [act, c, hb]

private theorem card_field_ge_two [Fintype K] : 2 ≤ Fintype.card K :=
  Fintype.one_lt_card

omit [Field K] in
private theorem exists_outside_pair [Fintype K] {a b : K} (hab : a ≠ b)
    (h : 2 < Fintype.card K) : ∃ s : K, s ≠ a ∧ s ≠ b := by
  classical
  have hc : ({a, b} : Finset K).card = 2 := by simp [hab]
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b} : Finset K)) (t := univ) (by rw [hc, card_univ]; exact h)
  exact ⟨s, by simpa using hs⟩

open Classical in
omit [Field K] in
private theorem univ_eq_pair [Fintype K] (h : Fintype.card K ≤ 2) {a b : K} (hab : a ≠ b) :
    (univ : Finset K) = {a,b} :=
  (eq_of_subset_of_card_le (subset_univ _) (by simpa [hab] using h)).symm

private theorem all_zero_or_one [Fintype K] (h : Fintype.card K ≤ 2) (s : K) :
    s = 0 ∨ s = 1 := by
  classical
  have hs : s ∈ ({0, 1} : Finset K) := univ_eq_pair h zero_ne_one ▸ mem_univ s
  simpa using hs

/-- Two factors that each have a fixed point can produce any map over a field with more
than two elements. In the binary field the fixed-point family is closed under composition. -/
theorem factor_iff [Fintype K] (P : I → K × K) :
    (∃ A B : I → K × K, hasFixedPoint A ∧ hasFixedPoint B ∧ comp A B = P) ↔
      hasFixedPoint P ∨ 2 < Fintype.card K := by
  constructor
  · rintro ⟨A, B, hA, hB, rfl⟩
    by_cases h : 2 < Fintype.card K
    · exact Or.inr h
    · refine Or.inl ((hasFixedPoint_iff _).2 fun i => ?_)
      obtain h0 | h1 := all_zero_or_one (le_of_not_gt h) (A i).1
      · exact Or.inl (by simp [comp, h0])
      · obtain h0' | h1' := all_zero_or_one (le_of_not_gt h) (B i).1
        · exact Or.inl (by simp [comp, h0'])
        · have ha := ((hasFixedPoint_iff A).1 hA i).resolve_left (not_not_intro h1)
          have hb := ((hasFixedPoint_iff B).1 hB i).resolve_left (not_not_intro h1')
          exact Or.inr (by simp [comp, ha, hb])
  · rintro (⟨c, hc⟩ | h)
    · let E : I → K × K := fun _ => (1,0)
      exact ⟨P, E, ⟨c,hc⟩, ⟨c, by funext i; simp [E, act]⟩,
        by funext i; simp [comp, E]⟩
    · obtain ⟨s, hs0, hs1⟩ := exists_outside_pair zero_ne_one h
      refine ⟨fun i => (s, (P i).2), fun i => ((P i).1 / s, 0),
        (hasFixedPoint_iff _).2 (fun _ => Or.inl hs1),
        (hasFixedPoint_iff _).2 (fun _ => Or.inr rfl), ?_⟩
      funext i
      apply Prod.ext
      · change s * ((P i).1 / s) = (P i).1
        rw [mul_comm, div_mul_cancel₀ _ hs0]
      · simp [comp]

private noncomputable def goodEquiv (K : Type*) [Field K] :
    {p : K × K // good p} ≃ ({a : K // a ≠ 1} × K) ⊕ Unit := by
  classical
  refine {
    toFun := fun p => if h : p.val.1 = 1 then .inr () else .inl (⟨p.val.1,h⟩,p.val.2)
    invFun := Sum.elim (fun p => ⟨(p.1,p.2),Or.inl p.1.property⟩)
      (fun _ => ⟨(1,0),Or.inr rfl⟩)
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨a,b⟩,h⟩
    by_cases ha : a = 1
    · have hb : b = 0 := h.resolve_left (not_not_intro ha)
      subst a
      subst b
      simp
    · simp [ha]
  · rintro (⟨⟨a,ha⟩,b⟩ | ⟨⟩) <;> simp [*]

/-- Each axis admits all translations of nonidentity slopes and the identity map. -/
theorem card_fixedPoint [Fintype I] [Fintype K] :
    Nat.card {P : I → K × K // hasFixedPoint P} =
      (Fintype.card K * (Fintype.card K - 1) + 1) ^ Fintype.card I := by
  classical
  let e := (Equiv.subtypeEquivRight (hasFixedPoint_iff (I := I) (K := K))).trans
    (Equiv.subtypePiEquivPi (p := fun _ : I => good))
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Nat.card_congr (goodEquiv K)]
  simp only [Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype_compl (fun a : K => a = 1), mul_comm]


section Matrices

variable {R : Type*} [Field R]

open Classical in
private noncomputable def axisMatrix (R : Type*) [Field R] (p : K × K) : Matrix K K R :=
  Matrix.of fun y x => if y = p.1 * x + p.2 then 1 else 0

open Classical in
/-- The forward matrix sends each input's basis vector to the basis vector of its output. -/
noncomputable def forward (R : Type*) [Field R] (P : I → K × K) :
    Matrix (I → K) (I → K) R :=
  Matrix.of fun y x => if y = act P x then 1 else 0

/-- Span of the forward matrices of maps with a fixed point. -/
def fixedSpan (R K I : Type*) [Field R] [Field K] :
    Submodule R (Matrix (I → K) (I → K) R) :=
  Submodule.span R (forward R '' {P | hasFixedPoint P})

private def axisSpan (R K : Type*) [Field R] [Field K] : Submodule R (Matrix K K R) :=
  Submodule.span R (axisMatrix R '' {p | good p})

private def lineSum (R : Type*) [Field R] [Fintype K] (p : K × K) : Matrix K K R →ₗ[R] R :=
  ∑ x, Matrix.entryLinearMap R R (p.1 * x + p.2) x

open Classical in
private theorem lineSum_axis [Fintype K] (p v : K × K) :
    lineSum R p (axisMatrix R v) =
      if p.1 = v.1 then (if p.2 = v.2 then (Fintype.card K : R) else 0) else 1 := by
  classical
  simp only [lineSum, LinearMap.sum_apply, Matrix.entryLinearMap_apply, axisMatrix,
    Matrix.of_apply]
  split_ifs with ha hb
  · simp [ha, hb]
  · simp [ha, hb]
  · let root := (v.2 - p.2) / (p.1 - v.1)
    have hden : p.1 - v.1 ≠ 0 := sub_ne_zero.mpr ha
    have he (x : K) : p.1 * x + p.2 = v.1 * x + v.2 ↔ x = root := by
      change _ ↔ x = (v.2 - p.2) / (p.1 - v.1)
      rw [eq_div_iff hden]
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    simp [he]

private theorem sum_axis [Fintype K] (a : K) :
    ∑ b : K, axisMatrix R (a,b) = Matrix.of (fun _ _ => 1 : K → K → R) := by
  classical
  ext y x
  simp only [Matrix.sum_apply, axisMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (y - a*x)]
  · simp
  · intro b _ hb
    apply ite_eq_right
    intro h
    apply hb
    apply (eq_sub_iff_add_eq).2
    simpa [add_comm] using h.symm
  · simp

private abbrev Label (K : Type*) [Field K] :=
  K ⊕ (Unit ⊕ ({a : K // a ≠ 0 ∧ a ≠ 1} × {b : K // b ≠ 0}))

private def param : Label K → K × K
  | .inl b => (0,b)
  | .inr (.inl _) => (1,0)
  | .inr (.inr (a,b)) => (a,b)

private theorem good_param (j : Label K) : good (param j) := by
  rcases j with b | (_ | ⟨a,b⟩)
  · exact Or.inl zero_ne_one
  · exact Or.inr rfl
  · exact Or.inl a.property.2

private theorem param_injective : Function.Injective (param : Label K → K × K) := by
  rintro (a | (⟨⟩ | ⟨⟨a,ha⟩,⟨b,hb⟩⟩)) (a' | (⟨⟩ | ⟨⟨a',ha'⟩,⟨b',hb'⟩⟩)) h
  all_goals simp_all [param, Prod.ext_iff, zero_ne_one, one_ne_zero, Ne.symm]

private theorem span_axis_basis [Fintype K] :
    Submodule.span R (Set.range (axisMatrix R ∘ (param : Label K → K × K))) =
      axisSpan R K := by
  classical
  apply le_antisymm
  · exact Submodule.span_le.2 (by
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨param j, good_param j, rfl⟩)
  · apply Submodule.span_le.2
    rintro _ ⟨⟨a,b⟩,h,rfl⟩
    let V := Submodule.span R (Set.range (axisMatrix R ∘ (param : Label K → K × K)))
    have hbasis (j : Label K) : axisMatrix R (param j) ∈ V :=
      Submodule.subset_span (Set.mem_range_self j)
    by_cases h0 : a = 0
    · subst a
      exact hbasis (.inl b)
    by_cases h1 : a = 1
    · have hb : b = 0 := h.resolve_left (not_not_intro h1)
      subst a
      subst b
      exact hbasis (.inr (.inl ()))
    by_cases hb : b = 0
    · subst b
      have hs : ∑ b : K, axisMatrix R (a,b) = ∑ b : K, axisMatrix R (0,b) :=
        (sum_axis a).trans (sum_axis 0).symm
      have he : axisMatrix R (a,0) =
          (∑ b : K, axisMatrix R (0,b)) -
            ∑ b ∈ univ.erase 0, axisMatrix R (a,b) := by
        rw [eq_sub_iff_add_eq, add_comm, sum_erase_add _ _ (mem_univ _), hs]
      rw [he]
      exact V.sub_mem (V.sum_mem fun b _ => hbasis (.inl b))
        (V.sum_mem fun b hmem => hbasis (.inr (.inr (⟨a,h0,h1⟩,⟨b,ne_of_mem_erase hmem⟩))))
    · exact hbasis (.inr (.inr (⟨a,h0,h1⟩,⟨b,hb⟩)))

private noncomputable def missing [DecidableEq K] (a : K) : K := if a = 1 then 1 else 0

private theorem avoids_missing [DecidableEq K] (i : Label K) (hi : (param i).1 ≠ 0) :
    (param i).2 ≠ missing (param i).1 := by
  rcases i with b | (⟨⟩ | ⟨a,b⟩)
  · exact absurd rfl hi
  · simp [param, missing, zero_ne_one]
  · simpa [param, missing, a.property.2] using b.property

private theorem right_param_slope (j : Unit ⊕
    ({a : K // a ≠ 0 ∧ a ≠ 1} × {b : K // b ≠ 0})) :
    (param (.inr j)).1 ≠ 0 := by
  rcases j with ⟨⟩ | ⟨a,b⟩
  · exact one_ne_zero
  · exact a.property.1

private theorem independent_axis_basis [Fintype K] [NeZero (Fintype.card K : R)] :
    LinearIndependent R (axisMatrix R ∘ (param : Label K → K × K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hright (j : Unit ⊕ ({a : K // a ≠ 0 ∧ a ≠ 1} × {b : K // b ≠ 0})) :
      c (.inr j) = 0 := by
    let p := param (.inr j)
    let sample := lineSum R p - lineSum R (p.1, missing p.1)
    have hsample (k : Label K) :
        sample (axisMatrix R (param k)) = if k = .inr j then (Fintype.card K : R) else 0 := by
      simp only [sample, LinearMap.sub_apply, lineSum_axis]
      by_cases hs : p.1 = (param k).1
      · have hnonzero : (param k).1 ≠ 0 := hs ▸ right_param_slope j
        have hm := (avoids_missing k hnonzero).symm
        have he : p.2 = (param k).2 ↔ k = .inr j := by
          constructor
          · intro h
            exact param_injective (Prod.ext hs h).symm
          · rintro rfl
            rfl
        simp [hs, hm, he]
      · simp [hs, show k ≠ .inr j from fun h => hs (by subst k; rfl)]
    have eqn := congrArg sample hc
    change sample (∑ k, c k • axisMatrix R (param k)) = sample 0 at eqn
    simp only [map_sum, map_smul, map_zero, hsample, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', mem_univ, ite_true] at eqn
    exact (mul_eq_zero.mp eqn).resolve_right (NeZero.ne _)
  rcases i with b | j
  · have eqn := congrArg (fun A : Matrix K K R => A b 0) hc
    change (∑ k, c k • axisMatrix R (param k)) b 0 = 0 at eqn
    simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_sum_type, hright,
      param, axisMatrix, Matrix.of_apply, zero_add, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at eqn
    simpa using eqn
  · exact hright j

end Matrices

section Tensor

open Module PiTensorProduct
open scoped TensorProduct

variable {R : Type*} [Field R] [Fintype K] [Fintype I]

omit [Field K] in
private theorem std_repr (A : Matrix K K R) (p : K × K) :
    (Matrix.stdBasis R K K).repr A p = A p.1 p.2 := by
  simp [Matrix.stdBasis, Matrix.ofLinearEquiv, Pi.basis_repr]

private def entries :
    ((I → K × K) → R) ≃ₗ[R] Matrix (I → K) (I → K) R where
  toFun := fun f => Matrix.of fun y x => f (fun i => (y i,x i))
  invFun := fun A p => A (fun i => (p i).1) (fun i => (p i).2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private noncomputable def tensorEntries :
    (⨂[R] (_ : I), Matrix K K R) ≃ₗ[R] Matrix (I → K) (I → K) R :=
  (Basis.piTensorProduct (fun _ => Matrix.stdBasis R K K)).repr ≪≫ₗ
    (Finsupp.linearEquivFunOnFinite R R (I → K × K)) ≪≫ₗ entries

omit [Field K] in
private theorem tensorEntries_tprod (A : I → Matrix K K R) (y x : I → K) :
    tensorEntries (tprod R A) y x = ∏ i, A i (y i) (x i) := by
  change (Basis.piTensorProduct (fun _ : I => Matrix.stdBasis R K K)).repr (tprod R A)
    (fun i => (y i,x i)) = _
  rw [Basis.piTensorProduct_repr_tprod_apply]
  simp only [std_repr]

private noncomputable def tensorMap :
    (⨂[R] (_ : I), axisSpan R K) →ₗ[R] Matrix (I → K) (I → K) R :=
  tensorEntries.toLinearMap ∘ₗ PiTensorProduct.map fun _ => (axisSpan R K).subtype

private theorem tensorMap_injective :
    Function.Injective (tensorMap (R := R) (K := K) (I := I)) := by
  obtain ⟨r, hr⟩ := (axisSpan R K).subtype.exists_leftInverse_of_injective
    (axisSpan R K).ker_subtype
  have he : PiTensorProduct.map (fun _ : I => r) ∘ₗ
      PiTensorProduct.map (fun _ : I => (axisSpan R K).subtype) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp, hr, PiTensorProduct.map_id]
  apply tensorEntries.injective.comp
  intro x y h
  have h' := congrArg (PiTensorProduct.map fun _ : I => r) h
  change (PiTensorProduct.map (fun _ : I => r) ∘ₗ
    PiTensorProduct.map (fun _ : I => (axisSpan R K).subtype)) x =
      (PiTensorProduct.map (fun _ : I => r) ∘ₗ
        PiTensorProduct.map (fun _ : I => (axisSpan R K).subtype)) y at h'
  simpa only [he, LinearMap.id_coe, id_eq] using h'

private theorem tensorMap_forward (P : I → K × K) (hP : ∀ i, axisMatrix R (P i) ∈ axisSpan R K) :
    tensorMap (tprod R fun i => ⟨axisMatrix R (P i), hP i⟩) = forward R P := by
  classical
  ext y x
  change tensorEntries (PiTensorProduct.map _ (tprod R _)) y x = _
  rw [PiTensorProduct.map_tprod, tensorEntries_tprod]
  simp only [Submodule.subtype_apply, axisMatrix, Matrix.of_apply, forward, act, funext_iff]
  simpa using (Fintype.prod_ite_zero (p := fun i : I => y i = (P i).1 * x i + (P i).2)
    (f := fun _ => (1 : R)))

private noncomputable def axisBasis [NeZero (Fintype.card K : R)] :
    Basis (Label K) R (axisSpan R K) :=
  (Basis.span (independent_axis_basis (R := R))).map
    (LinearEquiv.ofEq _ _ (span_axis_basis (R := R)))

private theorem axisBasis_apply [NeZero (Fintype.card K : R)] (j : Label K) :
    ((axisBasis (R := R) j : axisSpan R K) : Matrix K K R) = axisMatrix R (param j) := by
  simp [axisBasis]

private theorem tensorMap_range [NeZero (Fintype.card K : R)] :
    (tensorMap (I := I)).range = fixedSpan R K I := by
  classical
  apply le_antisymm
  · let b := Basis.piTensorProduct (fun _ : I => axisBasis (K := K) (R := R))
    rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, ⟨j,rfl⟩,rfl⟩
    let P : I → K × K := fun i => param (j i)
    have hj (i : I) : axisMatrix R (P i) ∈ axisSpan R K :=
      Submodule.subset_span ⟨P i, good_param (j i), rfl⟩
    have he : b j = tprod R fun i => ⟨axisMatrix R (P i), hj i⟩ := by
      rw [Basis.piTensorProduct_apply]
      congr 1
      funext i
      exact Subtype.ext (axisBasis_apply (j i))
    rw [he, tensorMap_forward]
    exact Submodule.subset_span ⟨P, (hasFixedPoint_iff P).2 (fun i => good_param (j i)), rfl⟩
  · apply Submodule.span_le.2
    rintro _ ⟨P, hP, rfl⟩
    have hs (i : I) : axisMatrix R (P i) ∈ axisSpan R K :=
      Submodule.subset_span ⟨P i, (hasFixedPoint_iff P).1 hP i, rfl⟩
    exact ⟨tprod R (fun i => ⟨axisMatrix R (P i), hs i⟩), tensorMap_forward P hs⟩

open Classical in
private theorem card_label : Fintype.card (Label K) = (Fintype.card K - 1)^2 + 2 := by
  classical
  have hc : Fintype.card {a : K // a ≠ 0 ∧ a ≠ 1} = Fintype.card K - 2 := by
    simpa [not_or, Fintype.card_subtype_eq_or_eq_of_ne zero_ne_one] using
      (Fintype.card_subtype_compl (fun a : K => a = 0 ∨ a = 1))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, hc]
  rw [show Fintype.card {b : K // b ≠ 0} = Fintype.card K - 1 by
    simp [Fintype.card_subtype_compl (fun b : K => b = 0)]]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (card_field_ge_two (K := K))
  rw [hk]
  norm_num
  ring

/-- The span dimension is the power of the single-axis rank, including the empty product. -/
theorem finrank_fixedSpan [NeZero (Fintype.card K : R)] :
    Module.finrank R (fixedSpan R K I) = ((Fintype.card K - 1)^2 + 2)^Fintype.card I := by
  classical
  rw [← tensorMap_range, LinearMap.finrank_range_of_inj tensorMap_injective,
    Module.finrank_eq_card_basis (Basis.piTensorProduct (fun _ : I => axisBasis (R := R) (K := K))),
    Fintype.card_fun, card_label]

end Tensor

section Membership

variable {R : Type*} [Field R] [Fintype K] [Fintype I]

open Classical in
/-- Sum the output columns over all coordinates except one, along diagonal inputs. -/
private noncomputable def axisSlice (i : I) : Matrix (I → K) (I → K) R →ₗ[R] Matrix K K R where
  toFun A := Matrix.of fun y x => ∑ z ∈ univ.filter (fun z : I → K => z i = y), A z (fun _ => x)
  map_add' A B := by
    ext y x
    simp only [Matrix.of_apply, Matrix.add_apply, sum_add_distrib]
  map_smul' c A := by
    ext y x
    simp only [Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum, RingHom.id_apply]

private theorem axisSlice_forward (i : I) (P : I → K × K) :
    axisSlice i (forward R P) = axisMatrix R (P i) := by
  classical
  ext y x
  simp only [axisSlice, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, forward, axisMatrix,
    sum_filter]
  rw [Finset.sum_eq_single (act P (fun _ => x))]
  · simp [act, eq_comm]
  · intro v _ hv
    simp [hv]
  · simp

private theorem axisSlice_mem (i : I) {M : Matrix (I → K) (I → K) R}
    (hM : M ∈ fixedSpan R K I) : axisSlice i M ∈ axisSpan R K := by
  have h : fixedSpan R K I ≤ (axisSpan R K).comap (axisSlice i) := by
    apply Submodule.span_le.2
    rintro _ ⟨P, hP, rfl⟩
    change axisSlice i (forward R P) ∈ axisSpan R K
    rw [axisSlice_forward]
    exact Submodule.subset_span ⟨P i, (hasFixedPoint_iff P).1 hP i, rfl⟩
  exact h hM

private theorem equal_translated_sums {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {M : Matrix K K R}
    (hM : M ∈ axisSpan R K) : lineSum R (1,x) M = lineSum R (1,y) M := by
  have h : axisSpan R K ≤ LinearMap.ker (lineSum R (1,x) - lineSum R (1,y)) := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨a,b⟩, (ha | hb), rfl⟩
    · simp [lineSum_axis, ha.symm]
    · have hb' : b = 0 := hb
      subst b
      simp [lineSum_axis, hx, hy]
  exact sub_eq_zero.mp (h hM)

private theorem axis_mem_binary (h₂ : Fintype.card K ≤ 2) (p : K × K) :
    axisMatrix R p ∈ axisSpan R K := by
  classical
  by_cases hp : good p
  · exact Submodule.subset_span ⟨p, hp, rfl⟩
  · obtain ⟨a,b⟩ := p
    have ha : a = 1 := not_ne_iff.mp (fun h => hp (Or.inl h))
    have hb : b ≠ 0 := fun h => hp (Or.inr h)
    subst a
    have hs : axisMatrix R (1,0) + axisMatrix R (1,b) = ∑ c : K, axisMatrix R (0,c) := by
      calc
        _ = ∑ c ∈ ({0,b} : Finset K), axisMatrix R (1,c) := (sum_pair hb.symm).symm
        _ = ∑ c : K, axisMatrix R (0,c) := by
          rw [← univ_eq_pair h₂ hb.symm, sum_axis, sum_axis]
    have he : axisMatrix R (1,b) =
        (∑ c : K, axisMatrix R (0,c)) - axisMatrix R (1,0) :=
      eq_sub_iff_add_eq.mpr (by rw [add_comm,hs])
    rw [he]
    exact (axisSpan R K).sub_mem
      ((axisSpan R K).sum_mem fun c _ => Submodule.subset_span ⟨(0,c), Or.inl zero_ne_one, rfl⟩)
      (Submodule.subset_span ⟨(1,0), Or.inr rfl, rfl⟩)

/-- Over a field of more than two elements, a forward matrix from an individual affine
map belongs to the fixed-point span exactly when its map has a fixed point. Over the
binary field every individual forward matrix belongs to the span. -/
theorem mem_fixedSpan_iff [NeZero (Fintype.card K : R)] (P : I → K × K) :
    forward R P ∈ fixedSpan R K I ↔ hasFixedPoint P ∨ Fintype.card K = 2 := by
  constructor
  · intro h
    by_cases h₂ : Fintype.card K ≤ 2
    · exact Or.inr (le_antisymm h₂ card_field_ge_two)
    · refine Or.inl ((hasFixedPoint_iff P).2 fun i => ?_)
      by_contra hn
      have ha : (P i).1 = 1 := not_ne_iff.mp (fun he => hn (Or.inl he))
      have hb : (P i).2 ≠ 0 := fun he => hn (Or.inr he)
      obtain ⟨s, hs0, hsb⟩ := exists_outside_pair hb.symm (lt_of_not_ge h₂)
      have hm := axisSlice_mem i h
      rw [axisSlice_forward] at hm
      have he := equal_translated_sums hb hs0 hm
      simp [lineSum_axis, ha, hsb, NeZero.ne (Fintype.card K : R)] at he
  · rintro (h | h)
    · exact Submodule.subset_span ⟨P,h,rfl⟩
    · rw [← tensorMap_range]
      have hm (i : I) : axisMatrix R (P i) ∈ axisSpan R K := axis_mem_binary h.le (P i)
      exact ⟨PiTensorProduct.tprod R (fun i => ⟨axisMatrix R (P i), hm i⟩),
        tensorMap_forward P hm⟩

end Membership

end D5.S3.Algebra.FiniteRings.FixedPointAffineSpan
