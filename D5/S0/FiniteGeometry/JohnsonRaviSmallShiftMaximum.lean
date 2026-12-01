/- GID: D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp mixed additive-triple maximum in ternary vector spaces for four and five shifts. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection

/-! # The mixed ternary additive-triple maximum for four and five shifts

The proof of the sharp upper bound splits off an affine plane and uses the
subadditivity of the sharp deficit on residues modulo nine.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

/-- The two sharp occupancy deficit rows, indexed modulo nine. -/
private def deficit (s : ℕ) (r : ZMod 9) : ℕ :=
  (if s = 4 then ![0, 3, 4, 3, 5, 5, 3, 4, 3] else
    ![0, 4, 6, 6, 8, 8, 6, 6, 4] : Fin 9 → ℕ) ⟨r.val, ZMod.val_lt r⟩

private theorem deficit_zero {s : ℕ} (hs : s = 4 ∨ s = 5) : deficit s 0 = 0 := by
  rcases hs with rfl | rfl <;> decide

private theorem deficit_subadditive {s : ℕ} (hs : s = 4 ∨ s = 5) (a b : ZMod 9) :
    deficit s (a + b) ≤ deficit s a + deficit s b := by
  rcases hs with rfl | rfl
  · exact (by decide +kernel : ∀ x y : ZMod 9, deficit 4 (x + y) ≤ deficit 4 x + deficit 4 y) a b
  · exact (by decide +kernel : ∀ x y : ZMod 9, deficit 5 (x + y) ≤ deficit 5 x + deficit 5 y) a b

private theorem deficit_sum_le {ι : Type*} {s : ℕ} (hs : s = 4 ∨ s = 5)
    (I : Finset ι) (m : ι → ℕ) :
    deficit s (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, deficit s (m i : ZMod 9) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [deficit_zero hs]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add]
    exact (deficit_subadditive hs _ _).trans (Nat.add_le_add_left ih _)

/-- The number of points in `C` whose translate by `a` still lies in `C`. -/
private def shiftCount {G : Type*} [Add G] [DecidableEq G] (C : Finset G) (a : G) : ℕ :=
  (C.filter fun b => a + b ∈ C).card

@[simp] private theorem shiftCount_zero {G : Type*} [AddZeroClass G] [DecidableEq G]
    (C : Finset G) : shiftCount C 0 = C.card := by
  simp [shiftCount]

private theorem shiftCount_le_card {G : Type*} [Add G] [DecidableEq G]
    (C : Finset G) (a : G) : shiftCount C a ≤ C.card :=
  Finset.card_filter_le _ _

@[simp] private theorem shiftCount_neg {G : Type*} [AddGroup G] [DecidableEq G]
    (C : Finset G) (a : G) : shiftCount C (-a) = shiftCount C a := by
  unfold shiftCount
  refine Finset.card_nbij' (fun b => -a + b) (fun b => a + b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    exact ⟨hb.2, by simpa using hb.1⟩
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    exact ⟨hb.2, by simpa using hb.1⟩
  · intro b _
    simp
  · intro b _
    simp

/-- The number of ordered triples in `A × C × C` with first plus second equal to third. -/
private def shiftTripleCount {G : Type*} [Add G] [DecidableEq G] (A C : Finset G) : ℕ :=
  ((A ×ˢ C ×ˢ C).filter fun p => p.1 + p.2.1 = p.2.2).card

private theorem shiftTripleCount_eq_sum_shiftCount {G : Type*} [Add G] [DecidableEq G]
    (A C : Finset G) : shiftTripleCount A C = ∑ a ∈ A, shiftCount C a := by
  simp only [shiftTripleCount, shiftCount, Finset.card_filter, Finset.sum_product,
    Finset.sum_ite_eq]

private abbrev Plane := ZMod 3 × ZMod 3

private def firstShift : Plane := (1, 0)
private def secondShift : Plane := (0, 1)

/-- The paired shift counts, with the zero shift contributing `C.card`. -/
private def planeScore (s : ℕ) (C : Finset Plane) : ℕ :=
  C.card + 2 * shiftCount C firstShift + (s - 3) * shiftCount C secondShift

-- Check all 512 subsets of the nine-point plane in the kernel.
set_option maxRecDepth 10000 in
private theorem allPlaneBounds :
    ∀ C : Finset Plane,
      planeScore 4 C + deficit 4 (C.card : ZMod 9) ≤ 4 * C.card ∧
      planeScore 5 C + deficit 5 (C.card : ZMod 9) ≤ 5 * C.card := by
  decide +kernel

private theorem planeScore_add_deficit_le {s : ℕ} (hs : s = 4 ∨ s = 5) (C : Finset Plane) :
    planeScore s C + deficit s (C.card : ZMod 9) ≤ s * C.card := by
  rcases hs with rfl | rfl
  · exact (allPlaneBounds C).1
  · exact (allPlaneBounds C).2

private theorem sum_planeScore_add_deficit_le {ι : Type*} {s : ℕ} (hs : s = 4 ∨ s = 5)
    (I : Finset ι) (C : ι → Finset Plane) :
    (∑ i ∈ I, planeScore s (C i)) + deficit s (↑(∑ i ∈ I, (C i).card) : ZMod 9) ≤
      s * ∑ i ∈ I, (C i).card := by
  calc
    _ ≤ ∑ i ∈ I, (planeScore s (C i) + deficit s ((C i).card : ZMod 9)) := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_left (deficit_sum_le hs I fun i => (C i).card) _
    _ ≤ ∑ i ∈ I, s * (C i).card :=
      Finset.sum_le_sum fun i _ => planeScore_add_deficit_le hs (C i)
    _ = _ := (Finset.mul_sum ..).symm

/-- Zero, both first-axis shifts and one or both second-axis shifts. -/
private def planeShifts (s : ℕ) : Finset Plane :=
  if s = 4 then {0, firstShift, -firstShift, secondShift}
  else {0, firstShift, -firstShift, secondShift, -secondShift}

private theorem card_planeShifts {s : ℕ} (hs : s = 4 ∨ s = 5) :
    (planeShifts s).card = s := by
  rcases hs with rfl | rfl <;> decide

private theorem shiftTripleCount_planeShifts {s : ℕ} (hs : s = 4 ∨ s = 5)
    (C : Finset Plane) : shiftTripleCount (planeShifts s) C = planeScore s C := by
  rw [shiftTripleCount_eq_sum_shiftCount, planeShifts]
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl,
      Finset.sum_insert (by decide : (0 : Plane) ∉ {firstShift, -firstShift, secondShift}),
      Finset.sum_insert (by decide : firstShift ∉ {-firstShift, secondShift}),
      Finset.sum_insert (by decide : -firstShift ∉ {secondShift})]
    simp only [Finset.sum_singleton, shiftCount_zero, shiftCount_neg, planeScore]
    omega
  · rw [ite_eq_right (by decide : (5 : ℕ) ≠ 4),
      Finset.sum_insert (by decide :
        (0 : Plane) ∉ {firstShift, -firstShift, secondShift, -secondShift}),
      Finset.sum_insert (by decide : firstShift ∉ {-firstShift, secondShift, -secondShift}),
      Finset.sum_insert (by decide : -firstShift ∉ {secondShift, -secondShift}),
      Finset.sum_insert (by decide : secondShift ∉ {-secondShift})]
    simp only [Finset.sum_singleton, shiftCount_zero, shiftCount_neg, planeScore]
    omega

private def smallPlaneWitness : ℕ → Finset Plane
  | 0 => ∅
  | 1 => {(0, 0)}
  | 2 => {(0, 0), (1, 0)}
  | 3 => {(0, 0), (1, 0), (2, 0)}
  | _ => {(0, 0), (1, 0), (2, 0), (0, 1)}

/-- An initial segment of a row and one adjacent point, or its complement. -/
private def planeWitness (m : Fin 10) : Finset Plane :=
  if m.val ≤ 4 then smallPlaneWitness m.val else Finset.univ \ smallPlaneWitness (9 - m.val)

private theorem allPlaneWitnesses : ∀ m : Fin 10,
    (planeWitness m).card = m.val ∧
    planeScore 4 (planeWitness m) + deficit 4 (m.val : ZMod 9) = 4 * m.val ∧
    planeScore 5 (planeWitness m) + deficit 5 (m.val : ZMod 9) = 5 * m.val := by
  decide +kernel

private theorem card_planeWitness (m : Fin 10) : (planeWitness m).card = m.val :=
  (allPlaneWitnesses m).1

private theorem planeScore_witness {s : ℕ} (hs : s = 4 ∨ s = 5) (m : Fin 10) :
    planeScore s (planeWitness m) + deficit s (m.val : ZMod 9) = s * m.val := by
  rcases hs with rfl | rfl
  · exact (allPlaneWitnesses m).2.1
  · exact (allPlaneWitnesses m).2.2

section Selection

variable {n : ℕ}

private theorem shiftCount_le_zero (B : Finset (Fin n → ZMod 3)) (a : Fin n → ZMod 3) :
    shiftCount B a ≤ shiftCount B 0 := by
  rw [shiftCount_zero]
  exact shiftCount_le_card B a

private theorem linearIndependent_of_ne_zero_of_ne_of_ne_neg
    {u v : Fin n → ZMod 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (hvu : v ≠ u) (hvneg : v ≠ -u) :
    LinearIndependent (ZMod 3) ![u, v] := by
  apply (LinearIndependent.pair_iff' (K := ZMod 3) hu).2
  intro c
  have hcases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := by decide
  rcases hcases c with rfl | rfl | rfl
  · simpa only [zero_smul] using hv.symm
  · simpa only [one_smul] using hvu.symm
  · simpa only [neg_smul, one_smul] using hvneg.symm

/-- Choose a best nonzero shift in `A`, then a best shift outside its direction and zero. -/
private theorem exists_independent_shiftCount_bound
    (A B : Finset (Fin n → ZMod 3)) (hA : 3 < A.card) :
    ∃ u ∈ A, ∃ v ∈ A, LinearIndependent (ZMod 3) ![u, v] ∧
      (∑ a ∈ A, shiftCount B a) ≤
        shiftCount B 0 + 2 * shiftCount B u + (A.card - 3) * shiftCount B v := by
  classical
  let score := shiftCount B
  have hnonzero : (A.erase 0).Nonempty := by
    rw [Finset.erase_eq]
    apply Finset.sdiff_nonempty_of_card_lt_card
    simp
    omega
  obtain ⟨u, hu, hu_max⟩ := (A.erase 0).exists_max_image score hnonzero
  obtain ⟨hu0, huA⟩ := Finset.mem_erase.mp hu
  let E : Finset (Fin n → ZMod 3) := {0, u, -u}
  have hE_card : E.card ≤ 3 := Finset.card_le_three
  have hrest : (A \ E).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card (hE_card.trans_lt hA)
  obtain ⟨v, hv, hv_max⟩ := (A \ E).exists_max_image score hrest
  obtain ⟨hvA, hvE⟩ := Finset.mem_sdiff.mp hv
  have hv0 : v ≠ 0 := fun h => hvE (by simp [E, h])
  have hvu : v ≠ u := fun h => hvE (by simp [E, h])
  have hvneg : v ≠ -u := fun h => hvE (by simp [E, h])
  have hv_le_u : score v ≤ score u := hu_max v (Finset.mem_erase.mpr ⟨hv0, hvA⟩)
  have hv_le_zero : score v ≤ score 0 := shiftCount_le_zero B v
  have hu_neg : u ≠ -u := by
    intro h
    apply hu0
    funext i
    have hscalar : ∀ x : ZMod 3, x = -x → x = 0 := by decide
    exact hscalar (u i) (congrFun h i)
  have hzero_not_mem : (0 : Fin n → ZMod 3) ∉ ({u, -u} : Finset _) := by
    simp [hu0, Ne.symm hu0]
  have hu_not_mem : u ∉ ({-u} : Finset _) := by
    simp [hu_neg]
  refine ⟨u, huA, v, hvA, linearIndependent_of_ne_zero_of_ne_of_ne_neg hu0 hv0 hvu hvneg, ?_⟩
  change (∑ a ∈ A, score a) ≤ score 0 + 2 * score u + (A.card - 3) * score v
  -- Above the runner-up score, only the three exceptional shifts can contribute.
  have hexcess :
      (∑ a ∈ A, (score a - score v)) ≤
        (score 0 - score v) + 2 * (score u - score v) := by
    calc
      (∑ a ∈ A, (score a - score v)) =
          ∑ a ∈ A ∩ E, (score a - score v) := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro a ha ha_inter
        have haE : a ∉ E := fun h => ha_inter (Finset.mem_inter.mpr ⟨ha, h⟩)
        exact Nat.sub_eq_zero_of_le (hv_max a (Finset.mem_sdiff.mpr ⟨ha, haE⟩))
      _ ≤ ∑ a ∈ E, (score a - score v) :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
      _ = (score 0 - score v) + 2 * (score u - score v) := by
        unfold E
        rw [Finset.sum_insert hzero_not_mem, Finset.sum_insert hu_not_mem,
          Finset.sum_singleton]
        dsimp [score]
        rw [shiftCount_neg, two_mul]
  have hcard : A.card = (A.card - 3) + 3 := by omega
  calc
    (∑ a ∈ A, score a) ≤ ∑ a ∈ A, (score v + (score a - score v)) := by
      exact Finset.sum_le_sum (fun a _ => by omega)
    _ = A.card * score v + ∑ a ∈ A, (score a - score v) := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
    _ ≤ A.card * score v + ((score 0 - score v) + 2 * (score u - score v)) :=
      Nat.add_le_add_left hexcess _
    _ = score 0 + 2 * score u + (A.card - 3) * score v := by
      conv_lhs => rw [hcard, Nat.add_mul]
      omega

end Selection

private abbrev F := ZMod 3
private abbrev Ambient (n : ℕ) := Fin n → F

/-- Split off the plane spanned by two independent shifts. -/
private theorem exists_plane_complement {n : ℕ} (u v : Ambient n)
    (huv : LinearIndependent F ![u, v]) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] Plane × W),
      IsCompl (Submodule.span F (Set.range ![u, v])) W ∧
        e u = ((1, 0), 0) ∧ e v = ((0, 1), 0) := by
  let P := Submodule.span F (Set.range ![u, v])
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl P
  let b : Basis (Fin 2) F P := Basis.span huv
  let f := b.equiv (Basis.finTwoProd F) (Equiv.refl (Fin 2))
  let e := (Submodule.prodEquivOfIsCompl P W hW).symm.trans
    (f.prodCongr (LinearEquiv.refl F W))
  refine ⟨W, e, hW, ?_, ?_⟩
  · have hu : (b 0 : Ambient n) = u := by
      change (Basis.span huv 0 : Ambient n) = u
      rw [Basis.coe_span_apply]
      rfl
    rw [← hu]
    simp [e, f]
  · have hv : (b 1 : Ambient n) = v := by
      change (Basis.span huv 1 : Ambient n) = v
      rw [Basis.coe_span_apply]
      rfl
    rw [← hv]
    simp [e, f]

/-- The complementary submodule has dimension `n - 2`. -/
private theorem exists_plane_coordinates {n : ℕ} (u v : Ambient n)
    (huv : LinearIndependent F ![u, v]) :
    ∃ e : Ambient n ≃ₗ[F] Plane × Ambient (n - 2),
      e u = ((1, 0), 0) ∧ e v = ((0, 1), 0) := by
  obtain ⟨W, e, _, hu, hv⟩ := exists_plane_complement u v huv
  have hd := e.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod,
    CommSemiring.finrank_self] at hd
  have hW : Module.finrank F W = n - 2 := by omega
  let b := Module.finBasisOfFinrankEq F W hW
  let f := b.equivFun
  refine ⟨e.trans ((LinearEquiv.refl F Plane).prodCongr f), ?_, ?_⟩
  · simp [hu]
  · simp [hv]

section Fibers

variable {M C : Type*} [AddCommGroup M] [AddCommGroup C]

/-- Pull a fiber back to the common nine-point plane. -/
private noncomputable def planeFiber (e : M ≃+ Plane × C) (B : Finset M) (c : C) :
    Finset Plane := by
  classical
  exact univ.filter fun p => e.symm (p, c) ∈ B

@[simp] private theorem mem_planeFiber (e : M ≃+ Plane × C) (B : Finset M)
    (c : C) (p : Plane) :
    p ∈ planeFiber e B c ↔ e.symm (p, c) ∈ B := by
  classical
  simp [planeFiber]

private theorem card_fiber_eq [DecidableEq C] (e : M ≃+ Plane × C) (B : Finset M) (c : C) :
    (planeFiber e B c).card =
      (B.filter fun x => (e x).2 = c).card := by
  classical
  apply Finset.card_bij (fun p _ => e.symm (p, c))
  · intro p hp
    simp [(mem_planeFiber e B c p).mp hp]
  · intro p _ q _ h
    exact congrArg Prod.fst (e.symm.injective h)
  · intro x hx
    obtain ⟨hB, hc⟩ := Finset.mem_filter.mp hx
    have h : ((e x).1, c) = e x := Prod.ext rfl hc.symm
    refine ⟨(e x).1, (mem_planeFiber e B c _).mpr ?_, ?_⟩
    · simpa [h] using hB
    · simp [h]

private theorem card_eq_sum_fibers [Fintype C] (e : M ≃+ Plane × C) (B : Finset M) :
    B.card = ∑ c : C, (planeFiber e B c).card := by
  classical
  simp_rw [card_fiber_eq]
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  exact Finset.mem_univ _

private theorem planeFiber_filter_shift [DecidableEq M] (e : M ≃+ Plane × C)
    (B : Finset M) (a : M) (d : Plane) (ha : e a = (d, 0)) (c : C) :
    planeFiber e (B.filter fun b => a + b ∈ B) c =
      (planeFiber e B c).filter (fun p => d + p ∈ planeFiber e B c) := by
  classical
  ext p
  have h : e.symm (d + p, c) = a + e.symm (p, c) := by
    apply e.injective
    simp [ha]
  simp [h]

private theorem shiftCount_eq_sum_planeFibers [DecidableEq M] [Fintype C]
    (e : M ≃+ Plane × C) (B : Finset M) (a : M) (d : Plane) (ha : e a = (d, 0)) :
    shiftCount B a = ∑ c : C, shiftCount (planeFiber e B c) d := by
  unfold shiftCount
  rw [card_eq_sum_fibers e]
  simp_rw [planeFiber_filter_shift e B a d ha]

end Fibers

private theorem weighted_shiftCount_eq_sum_planeFibers {M C : Type*}
    [AddCommGroup M] [AddCommGroup C] [DecidableEq M] [Fintype C]
    (e : M ≃+ Plane × C) (B : Finset M) (u v : M) (s : ℕ)
    (hu : e u = (firstShift, 0)) (hv : e v = (secondShift, 0)) :
    shiftCount B 0 + 2 * shiftCount B u + (s - 3) * shiftCount B v =
      ∑ c : C, planeScore s (planeFiber e B c) := by
  rw [shiftCount_zero, card_eq_sum_fibers e B,
    shiftCount_eq_sum_planeFibers e B u _ hu, shiftCount_eq_sum_planeFibers e B v _ hv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rfl

private theorem orderedTriples_add_deficit_le {n s : ℕ} (hs : s = 4 ∨ s = 5)
    (A B : Finset (Ambient n)) (hA : A.card = s) :
    shiftTripleCount A B + deficit s (B.card : ZMod 9) ≤ s * B.card := by
  obtain ⟨u, _, v, _, huv, hselect⟩ :=
    exists_independent_shiftCount_bound A B (by omega)
  rw [hA] at hselect
  obtain ⟨e, hu, hv⟩ := exists_plane_coordinates u v huv
  rw [shiftTripleCount_eq_sum_shiftCount]
  refine (Nat.add_le_add_right hselect _).trans ?_
  rw [weighted_shiftCount_eq_sum_planeFibers e.toAddEquiv B u v s hu hv,
    card_eq_sum_fibers e.toAddEquiv B]
  exact sum_planeScore_add_deficit_le hs univ (planeFiber e.toAddEquiv B)

section Attainment

variable {M C : Type*} [AddCommGroup M] [AddCommGroup C] [Fintype M]

/-- Assemble a set with any prescribed plane fibers. -/
private noncomputable def assemblePlanes (e : M ≃+ Plane × C)
    (S : C → Finset Plane) : Finset M :=
  univ.filter fun x => (e x).1 ∈ S (e x).2

@[simp] private theorem planeFiber_assemblePlanes (e : M ≃+ Plane × C)
    (S : C → Finset Plane) (c : C) :
    planeFiber e (assemblePlanes e S) c = S c := by
  classical
  ext p
  simp [assemblePlanes]

variable [Fintype C]

omit [AddCommGroup C] in
private theorem sum_full_residue [DecidableEq C] (T : Finset C) (z : C) (hz : z ∉ T)
    (R : Finset Plane) (w : Finset Plane → ℕ) (hw : w ∅ = 0) :
    (∑ c : C, w (if c ∈ T then univ else if c = z then R else ∅)) =
      T.card * w univ + w R := by
  classical
  calc
    _ = ∑ c : C, ((if c ∈ T then w univ else 0) + (if c = z then w R else 0)) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∈ T
      · have hne : c ≠ z := fun h => hz (h ▸ hc)
        simp [hc, hne]
      · by_cases he : c = z <;> simp [hc, he, hw, hz]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_mem, Finset.sum_ite_eq']

end Attainment

private def liftPlane {M C : Type*} [AddCommGroup M] [AddCommGroup C]
    (e : M ≃+ Plane × C) : Plane ↪ M where
  toFun d := e.symm (d, 0)
  inj' _ _ h := congrArg Prod.fst (e.symm.injective h)

private theorem shiftTripleCount_liftPlane {M C : Type*}
    [AddCommGroup M] [AddCommGroup C] [DecidableEq M] [Fintype C]
    (e : M ≃+ Plane × C) (D : Finset Plane) (B : Finset M) :
    shiftTripleCount (D.map (liftPlane e)) B =
      ∑ c : C, shiftTripleCount D (planeFiber e B c) := by
  simp only [shiftTripleCount_eq_sum_shiftCount, Finset.sum_map]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact shiftCount_eq_sum_planeFibers e B (liftPlane e d) d (e.apply_symm_apply _)

private theorem planeScore_univ {s : ℕ} (hs : s = 4 ∨ s = 5) :
    planeScore s univ = 9 * s := by
  rcases hs with rfl | rfl <;> decide +kernel

private theorem exists_orderedTriples_add_deficit_eq {n s t : ℕ}
    (hn : 2 ≤ n) (hs : s = 4 ∨ s = 5) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧
      shiftTripleCount A B + deficit s (t : ZMod 9) = s * t := by
  classical
  let i : Fin 2 ↪ Fin n := Fin.castLEEmb hn
  let u : Ambient n := Pi.single (i 0) 1
  let v : Ambient n := Pi.single (i 1) 1
  have huv : LinearIndependent F ![u, v] := by
    convert (Pi.linearIndependent_single_one (Fin n) F).comp i i.injective using 1
    funext j
    fin_cases j <;> rfl
  obtain ⟨coordinates, _, _⟩ := exists_plane_coordinates u v huv
  let e := coordinates.toAddEquiv
  have hcap : 3 ^ n = 9 * Fintype.card (Ambient (n - 2)) := by
    simpa [Fintype.card_fun, Fintype.card_prod, ZMod.card] using
      Fintype.card_congr e.toEquiv
  have hq : t / 9 < Fintype.card (Ambient (n - 2)) := by omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Ambient (n - 2)))) (n := t / 9) (by simpa using hq.le)
  have hlt : T.card < (univ : Finset (Ambient (n - 2))).card := by simpa [hT] using hq
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let r : Fin 10 := ⟨t % 9, by omega⟩
  let R := planeWitness r
  let S : Ambient (n - 2) → Finset Plane := fun c =>
    if c ∈ T then univ else if c = z then R else ∅
  let B := assemblePlanes e S
  refine ⟨(planeShifts s).map (liftPlane e), B, ?_, ?_, ?_⟩
  · rw [Finset.card_map, card_planeShifts hs]
  · rw [card_eq_sum_fibers e B]
    simp only [B, planeFiber_assemblePlanes, S]
    rw [sum_full_residue T z hz R Finset.card Finset.card_empty, hT, card_planeWitness]
    have hplane : (univ : Finset Plane).card = 9 := by decide
    rw [hplane]
    change t / 9 * 9 + t % 9 = t
    omega
  · rw [shiftTripleCount_liftPlane]
    simp only [B, planeFiber_assemblePlanes, shiftTripleCount_planeShifts hs, S]
    rw [sum_full_residue T z hz R (planeScore s) (by simp [planeScore, shiftCount]),
      planeScore_univ hs, hT]
    have hR := planeScore_witness hs r
    change planeScore s R + deficit s ((t % 9 : ℕ) : ZMod 9) = s * (t % 9) at hR
    rw [ZMod.natCast_mod] at hR
    have ht' : t = (t / 9) * 9 + t % 9 := by omega
    calc
      _ = s * ((t / 9) * 9) + (planeScore s R + deficit s (t : ZMod 9)) := by ac_rfl
      _ = s * t := by rw [hR, ← Nat.mul_add, ← ht']

private theorem residue_identity {s : ℕ} (hs : s = 4 ∨ s = 5) (r : ZMod 9) :
    s * r.val + (9 - s) * max (r.val - 3) (2 * r.val - 9) =
      r.val ^ 2 + deficit s r := by
  rcases hs with rfl | rfl
  · exact (by decide +kernel : ∀ x : ZMod 9,
      4 * x.val + (9 - 4) * max (x.val - 3) (2 * x.val - 9) = x.val ^ 2 + deficit 4 x) r
  · exact (by decide +kernel : ∀ x : ZMod 9,
      5 * x.val + (9 - 5) * max (x.val - 3) (2 * x.val - 9) = x.val ^ 2 + deficit 5 x) r

private theorem score_eq_formula {s : ℕ} (hs : s = 4 ∨ s = 5) (t : ℕ) :
    s * t - deficit s (t : ZMod 9) =
      s * (t - t % 9) + (t % 9) ^ 2 - (9 - s) * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)) := by
  have h := residue_identity hs (t : ZMod 9)
  rw [ZMod.val_natCast] at h
  have ht : s * t = s * (t - t % 9) + s * (t % 9) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le t 9)]
  rw [zero_max]
  omega

/-- The exact maximum of the literal ordered-triple count in Johnson–Ravi Problem 7.1
at four and five shifts, including empty `B` and zero remainder. -/
theorem result {n s t : ℕ} (hn : 3 ≤ n)
    (hs : s = 4 ∨ s = 5) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * (t - t % 9) + (t % 9) ^ 2 -
        (9 - s) * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9))) := by
  rw [← score_eq_formula hs t]
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ := exists_orderedTriples_add_deficit_eq (by omega : 2 ≤ n) hs ht
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq h⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := orderedTriples_add_deficit_le hs A B hA
    rw [hB] at h
    omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
