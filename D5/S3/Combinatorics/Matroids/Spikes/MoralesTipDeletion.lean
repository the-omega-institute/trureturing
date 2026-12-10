/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.ringChar_eq_two; premises=D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.matroid_endpointRanks,D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allB_indep,D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.allA_dep,D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.switch_dep
   digest: The concrete spike endpoints realize the ranks and dependent transversals. -/

import D5.S3.Combinatorics.Matroids.Spikes.MoralesMatroidBridge
import D5.S3.Combinatorics.Matroids.Spikes.MoralesField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

open Set Submodule Module
open scoped BigOperators

namespace MoralesTipDeletion

open MoralesMatroidBridge
open Morales (F16)

abbrev Space := Fin 6 → F16

/-- Number the legs in pair order, with the false leg first in each pair. -/
def legIndex (i : Leg) : Fin 6 :=
  ⟨2 * i.1.val + i.2.toNat, by cases i.2 <;> simp <;> omega⟩

theorem legIndex_injective : Function.Injective legIndex := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  have hv := congrArg Fin.val h
  change 2 * i.val + e.toNat = 2 * j.val + f.toNat at hv
  cases e <;> cases f <;> simp at hv ⊢ <;> omega

theorem legIndex_surjective : Function.Surjective legIndex := by
  intro j
  refine ⟨(⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1)), Fin.ext ?_⟩
  change 2 * (j.val / 2) + (decide (j.val % 2 = 1)).toNat = j.val
  by_cases h : j.val % 2 = 1 <;> simp [h] <;> omega

noncomputable def legEquiv : Leg ≃ Fin 6 := Equiv.ofBijective legIndex ⟨legIndex_injective, legIndex_surjective⟩

def parameter (i : Fin 6) : F16 := F16.bits ([2, 3, 4, 5, 8, 9][i.val]?.getD 0)

def tip : Space := fun r => if r = 5 then 1 else 0

def first (i : Fin 6) : Space :=
  fun r => if r = 5 then 0 else (if i = r then 1 else 0) - (if i = 5 then 1 else 0)

def second (i : Fin 6) : Space := first i + parameter i • tip

/-- The twelve columns of Morales's matrix in §3.1, after deleting its tip column. -/
def columns (e : Endpoint) : Space := if e.2 then second (legIndex e.1) else first (legIndex e.1)

@[simp] theorem columns_first (i : Leg) : columns (i, false) = first (legIndex i) := rfl
@[simp] theorem columns_second (i : Leg) : columns (i, true) = second (legIndex i) := rfl

private theorem parameter_ne_zero (i : Fin 6) : parameter i ≠ 0 := by
  fin_cases i <;> decide +kernel

private theorem parameter_sum : (∑ i, parameter i) = 1 := by
  rw [Fin.sum_univ_six]
  decide +kernel

private theorem projected_sum_at (c : Fin 6 → F16) {r : Fin 6} (hr : r ≠ 5) :
    (∑ i, c i • first i) r = c r - c 5 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, first, hr, ite_false]
  simp [mul_sub, Finset.sum_sub_distrib, mul_ite]

private theorem projected_sum_last (c : Fin 6 → F16) :
    (∑ i, c i • first i) 5 = 0 := by
  simp [Finset.sum_apply, first]

private theorem coeff_eq_of_relation (c : Fin 6 → F16) (x : F16)
    (h : (∑ i, c i • first i) + x • tip = 0) (i : Fin 6) : c i = c 5 := by
  by_cases hi : i = 5
  · rw [hi]
  · have hc := congrFun h i
    change (∑ j, c j • first j) i + x * tip i = 0 at hc
    rw [projected_sum_at c hi, show tip i = 0 by simp [tip, hi], mul_zero, add_zero] at hc
    exact sub_eq_zero.mp hc

private theorem projected_indep (s : Finset (Fin 6)) (hs : s ≠ Finset.univ) :
    LinearIndepOn F16 first (s : Set (Fin 6)) := by
  classical
  refine linearIndepOn_finset_iff.mpr fun c hc i hi => ?_
  let d (j : Fin 6) := if j ∈ s then c j else 0
  have hd : ∑ j, d j • first j = ∑ j ∈ s, c j • first j := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (by
      intro j _ hj
      simp [d, hj])]
    exact Finset.sum_congr rfl (fun j hj => by simp [d, hj])
  have hEq := coeff_eq_of_relation d 0 (by rw [hd, hc, zero_smul, add_zero])
  have ⟨j, hj⟩ : ∃ j, j ∉ s := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  have hZero : d 5 = 0 := (hEq j).symm.trans (ite_eq_right hj)
  simpa [d, hi] using (hEq i).trans hZero

private theorem projected_rank (s : Finset (Fin 6)) (hs : s ≠ Finset.univ) :
    finrank F16 (span F16 (first '' (s : Set (Fin 6))) ⊔ span F16 {tip} : Submodule F16 Space)
      = s.card + 1 := by
  have hTip : tip ∉ span F16 (first '' (s : Set (Fin 6))) := by
    intro h
    have hLe : span F16 (first '' (s : Set (Fin 6))) ≤
        LinearMap.ker (LinearMap.proj (R := F16) (φ := fun _ : Fin 6 => F16) 5) := by
      refine span_le.mpr ?_
      rintro _ ⟨i, -, rfl⟩
      exact LinearMap.mem_ker.mpr (by simp [first])
    have hBad : (1 : F16) = 0 := hLe h
    exact one_ne_zero hBad
  rw [Submodule.finrank_sup_span_singleton hTip,
    finrank_span_image_eq_ncard s.finite_toSet (projected_indep s hs), Set.ncard_coe_finset]

private theorem second_indep : LinearIndependent F16 second := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have hSplit : (∑ j, c j • first j) + (∑ j, c j * parameter j) • tip = 0 := by
    simpa only [second, smul_add, smul_smul, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_smul] using hc
  have hEq := coeff_eq_of_relation c (∑ j, c j * parameter j) hSplit
  have hLast := congrFun hSplit 5
  change (∑ j, c j • first j) 5 + (∑ j, c j * parameter j) * tip 5 = 0 at hLast
  rw [projected_sum_last, zero_add, show tip 5 = 1 by rfl, mul_one] at hLast
  simp_rw [hEq, ← Finset.mul_sum, parameter_sum, mul_one] at hLast
  exact (hEq i).trans hLast

private theorem sum_transversal (s : Fin 6 → Bool) :
    (∑ i, if s i then second i else first i) = (∑ i, if s i then parameter i else 0) • tip := by
  have hFirst : (∑ i, first i) = 0 := by
    funext r
    change (∑ i, first i) r = 0
    by_cases hr : r = 5
    · subst r
      simpa only [one_smul] using projected_sum_last (fun _ => 1)
    · simpa only [one_smul, sub_self] using projected_sum_at (fun _ => 1) hr
  have hSplit (i : Fin 6) :
      (if s i then second i else first i) = first i + (if s i then parameter i else 0) • tip := by
    cases s i <;> simp [second]
  simp only [hSplit, Finset.sum_add_distrib, ← Finset.sum_smul, hFirst, zero_add]

private theorem fullLeg_span (i : Leg) :
    span F16 (columns '' fullLeg i) =
      span F16 {first (legIndex i)} ⊔ span F16 {tip} := by
  rw [fullLeg, Set.image_insert_eq, Set.image_singleton, columns_first, columns_second]
  apply le_antisymm
  · apply span_le.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Submodule.mem_sup_left (subset_span (mem_singleton _)),
      add_mem (Submodule.mem_sup_left (subset_span (mem_singleton _)))
        (smul_mem _ _ (Submodule.mem_sup_right (subset_span (mem_singleton _))))⟩
  · refine sup_le (span_le.mpr ?_) (span_le.mpr ?_)
    · exact Set.singleton_subset_iff.mpr (subset_span (mem_insert _ _))
    · rw [Set.singleton_subset_iff]
      have ha := subset_span (R := F16) (mem_insert (first (legIndex i)) {second (legIndex i)})
      have hb : second (legIndex i) ∈ span F16 {first (legIndex i), second (legIndex i)} :=
        subset_span (mem_insert_of_mem _ (mem_singleton _))
      have h := smul_mem _ (parameter (legIndex i))⁻¹ (sub_mem hb ha)
      have he : (parameter (legIndex i))⁻¹ • (second (legIndex i) - first (legIndex i)) =
          tip := by
        rw [second, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (parameter_ne_zero _),
          one_smul]
      exact he ▸ h

private theorem endpoint_span (i : Leg) (e : Bool) :
    span F16 {columns (i, e)} ⊔ span F16 {tip} =
      span F16 {first (legIndex i)} ⊔ span F16 {tip} := by
  cases e
  · rfl
  · rw [columns_second]
    apply le_antisymm
    · refine sup_le (span_le.mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right
      exact add_mem (Submodule.mem_sup_left (subset_span (mem_singleton _)))
        (smul_mem _ _ (Submodule.mem_sup_right (subset_span (mem_singleton _))))
    · refine sup_le (span_le.mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right
      have h := sub_mem
        (Submodule.mem_sup_left (subset_span (R := F16) (mem_singleton (second (legIndex i)))) :
          second (legIndex i) ∈ span F16 {second (legIndex i)} ⊔ span F16 {tip})
        (smul_mem _ (parameter (legIndex i)) (Submodule.mem_sup_right (subset_span (mem_singleton tip))))
      have he : second (legIndex i) - parameter (legIndex i) • tip = first (legIndex i) := by
        rw [second, add_sub_cancel_right]
      exact he ▸ h

private theorem rank_single (i : Fin 6) :
    finrank F16 (span F16 {first i} ⊔ span F16 {tip} : Submodule F16 Space) = 2 := by
  have hCard : ({i} : Finset (Fin 6)).card = 1 := Finset.card_singleton i
  have hProper : ({i} : Finset (Fin 6)) ≠ Finset.univ := by
    intro h
    rw [h] at hCard
    simp at hCard
  have hRank := projected_rank {i} hProper
  rw [Finset.coe_singleton, Set.image_singleton, hCard] at hRank
  exact hRank

private theorem rank_pair {i j : Fin 6} (hij : i ≠ j) :
    finrank F16 ((span F16 {first i} ⊔ span F16 {first j}) ⊔ span F16 {tip} :
      Submodule F16 Space) = 3 := by
  have hCard : ({i, j} : Finset (Fin 6)).card = 2 :=
    Finset.card_pair hij
  have hProper : ({i, j} : Finset (Fin 6)) ≠ Finset.univ := by
    intro h
    rw [h] at hCard
    simp at hCard
  rw [← Submodule.span_union, Set.singleton_union]
  have hRank := projected_rank {i, j} hProper
  rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, hCard] at hRank
  exact hRank

private theorem rank_triple {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank F16 (span F16 {first i, first j, first k} ⊔ span F16 {tip} :
      Submodule F16 Space) = 4 := by
  have hCard : ({i, j, k} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  have hProper : ({i, j, k} : Finset (Fin 6)) ≠ Finset.univ := by
    intro h
    rw [h] at hCard
    simp at hCard
  have hRank := projected_rank {i, j, k} hProper
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton, hCard] at hRank
  exact hRank

theorem allB_indep : LinearIndepOn F16 columns (range allB) := by
  apply (linearIndepOn_range_iff allB.injective columns).mpr
  change LinearIndependent F16 (second ∘ legEquiv)
  exact (linearIndependent_equiv (f := second) legEquiv).mpr second_indep

theorem endpointRanks : EndpointRanks (fun X => finrank F16 (span F16 (columns '' X))) := by
  constructor
  · intro i
    rw [fullLeg_span]
    exact rank_single _
  · intro i j _ hij
    rw [Set.image_union, Submodule.span_union, fullLeg_span, fullLeg_span]
    rw [sup_sup_sup_comm, sup_idem]
    exact rank_pair (legIndex_injective.ne hij)
  · intro i hp hq
    have hSup (A B T : Submodule F16 Space) : (A ⊔ T) ⊔ (B ⊔ T) = (A ⊔ B) ⊔ T := by
      rw [sup_sup_sup_comm A T B T, sup_idem]
    rw [Set.image_union, Set.image_union, Submodule.span_union, Submodule.span_union,
      fullLeg_span, fullLeg_span, fullLeg_span, hSup, hSup]
    have hRank := rank_triple (i := legIndex (0, false)) (j := legIndex (0, true)) (k := legIndex i)
      (by decide) (legIndex_injective.ne hp.symm) (legIndex_injective.ne hq.symm)
    rw [Submodule.span_insert, Submodule.span_insert, ← sup_assoc] at hRank
    exact hRank
  · intro i j hj e
    have hij : i ≠ j := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨hi, rfl⟩
      · decide
      · exact hi
    rw [Set.image_union, Submodule.span_union, Set.image_singleton, fullLeg_span]
    rw [show (span F16 {first (legIndex j)} ⊔ span F16 {tip}) ⊔ span F16 {columns (i, e)} =
        span F16 {first (legIndex j)} ⊔ (span F16 {columns (i, e)} ⊔ span F16 {tip}) by ac_rfl,
      endpoint_span, ← sup_assoc]
    exact rank_pair (legIndex_injective.ne hij.symm)

theorem allA_dep : ¬ LinearIndepOn F16 columns (range allA) := by
  rw [linearIndepOn_range_iff allA.injective columns]
  change ¬ LinearIndependent F16 (first ∘ legEquiv)
  rw [linearIndependent_equiv]
  apply Fintype.not_linearIndependent_iff.mpr
  refine ⟨fun _ => 1, ?_, ⟨0, one_ne_zero⟩⟩
  simpa only [one_smul, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_smul] using
    sum_transversal (fun _ => false)

private def takeSecond (j : Fin 3) (i : Fin 6) : Bool := decide (i.val / 2 ≠ j.val)

private theorem takeSecond_sum (j : Fin 3) :
    (∑ i, if takeSecond j i then parameter i else 0) = 0 := by
  rw [Fin.sum_univ_six]
  fin_cases j <;> decide +kernel

theorem switch_dep (j : Fin 3) : ¬ LinearIndepOn F16 columns (range (switch j)) := by
  rw [linearIndepOn_range_iff (switch j).injective columns]
  have hEq : columns ∘ switch j =
      (fun i => if takeSecond j i then second i else first i) ∘ legEquiv := by
    funext i
    have hIndex : (legEquiv i).val / 2 = i.1.val := by
      change (2 * i.1.val + i.2.toNat) / 2 = i.1.val
      have hBit : i.2.toNat < 2 := by cases i.2 <;> decide
      omega
    change (if (if i.1 = j then false else true) then second (legEquiv i)
      else first (legEquiv i)) = _
    simp only [Function.comp_apply, takeSecond, hIndex]
    by_cases h : i.1 = j
    · subst j
      simp
    · have hVal : i.1.val ≠ j.val := fun e => h (Fin.ext e)
      simp [h, hVal]
  rw [hEq, linearIndependent_equiv]
  apply Fintype.not_linearIndependent_iff.mpr
  refine ⟨fun _ => 1, ?_, ⟨0, one_ne_zero⟩⟩
  simpa only [one_smul, takeSecond_sum, zero_smul] using sum_transversal (takeSecond j)

/-- The concrete tip deletion, defined by independence of its F16 columns. -/
noncomputable def matroid : Matroid Endpoint := columnMatroid (K := F16) columns

theorem represents : Represents (K := F16) matroid columns := columnMatroid_represents columns

@[simp] theorem ground : matroid.E = univ := columnMatroid_ground (K := F16) columns

private theorem subset_ground (X : Set Endpoint) : X ⊆ matroid.E :=
  ground ▸ subset_univ X

theorem matroid_endpointRanks : EndpointRanks (fun X => (matroid.eRk X).toNat) := by
  have hDim (X : Set Endpoint) := represents.finrank_span_image (subset_ground X) X.toFinite
  exact (funext hDim) ▸ endpointRanks

theorem allB_isBase : matroid.IsBase (range allB) := by
  apply Matroid.isBasis_ground_iff.mp
  have hB : finrank F16 (span F16 (columns '' range allB)) = 6 := by
    rw [finrank_span_image_eq_ncard (finite_range _) allB_indep]
    simp [Set.ncard_range_of_injective allB.injective]
  have hDim : finrank F16 (span F16 (columns '' matroid.E)) = 6 := by
    apply le_antisymm
    · exact (Submodule.finrank_le _).trans_eq (by simp [Space])
    · exact hB.ge.trans (Submodule.finrank_mono (span_mono (image_mono (subset_ground _))))
  have hRank : matroid.eRk matroid.E = 6 :=
    (ENat.toNat_eq_iff (by decide : (6 : ℕ) ≠ 0)).mp
      ((represents.finrank_span_image (subset_refl _) matroid.E.toFinite).symm.trans hDim)
  have hIndep := (represents _ (subset_ground _)).mpr allB_indep
  apply hIndep.isBasis_of_eRk_ge (finite_range _) (subset_ground _)
  rw [hRank]
  exact (ENat.toNat_eq_iff (by decide : (6 : ℕ) ≠ 0)).mp
    ((represents.finrank_span_image (subset_ground _) (finite_range allB)).symm.trans hB) |>.ge

/-- Every representation of the concrete tip deletion over a field has characteristic two. -/
theorem ringChar_eq_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : Endpoint → V} (hv : Represents (K := K) matroid v) : ringChar K = 2 :=
  ringChar_eq_two_of_endpointRanks ground hv matroid_endpointRanks
    ((represents _ (subset_ground _)).mpr allB_indep)
    ((represents _ (subset_ground _)).not.mpr allA_dep)
    (fun j => (represents _ (subset_ground _)).not.mpr (switch_dep j))

end MoralesTipDeletion
