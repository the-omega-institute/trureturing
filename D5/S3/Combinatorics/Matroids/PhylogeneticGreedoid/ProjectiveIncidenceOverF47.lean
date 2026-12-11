/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three families of 105 directions in the projective plane over the field of order 47 admit a common transversal line. -/

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
open Module Finset

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ProjectiveIncidenceOverF47

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩
abbrev K := ZMod 47
abbrev V := Fin 3 → K
abbrev D := Module.Dual K V

noncomputable local instance : Fintype D :=
  letI : Finite D := Finite.of_injective (fun f : D => (f : V → K)) DFunLike.coe_injective
  Fintype.ofFinite D

noncomputable def nonzeroDual : Finset D := by
  classical
  exact univ.erase 0

private lemma dimV : finrank K V = 3 := by simp [V]

private lemma nonzeroDual_card : nonzeroDual.card = 103822 := by
  classical
  have h : Fintype.card D = 103823 := by
    rw [Module.card_eq_pow_finrank (K := K), Subspace.dual_finrank_eq, dimV]
    norm_num [K, ZMod.card]
  simp [nonzeroDual, h]

private lemma annihilator_card {ι : Type*} [Fintype ι] (v : ι → V)
    (hv : LinearIndependent K v) :
    (nonzeroDual.filter (fun f => ∀ i, f (v i) = 0)).card =
      47 ^ (3 - Fintype.card ι) - 1 := by
  classical
  let W := Submodule.span K (Set.range v)
  have hW : finrank K W = Fintype.card ι :=
    ((linearIndependent_iff_card_eq_finrank_span).mp hv).symm
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hW, dimV] at hdim
  have hd : finrank K W.dualAnnihilator = 3 - Fintype.card ι := by omega
  let : Fintype W.dualAnnihilator := Fintype.ofFinite _
  have hc : Fintype.card W.dualAnnihilator = 47 ^ (3 - Fintype.card ι) := by
    rw [Module.card_eq_pow_finrank (K := K), hd, ZMod.card]
  have he (f : D) : (∀ i, f (v i) = 0) ↔ f ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h
      have hle : W ≤ f.ker := Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact LinearMap.mem_ker.mpr (h i))
      intro w hw
      exact LinearMap.mem_ker.mp (hle hw)
    · intro h i
      exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  have hall : (univ.filter (fun f : D => ∀ i, f (v i) = 0)).card =
      47 ^ (3 - Fintype.card ι) := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight he)).trans hc
  rw [nonzeroDual, Finset.filter_erase, Finset.card_erase_of_mem, hall]
  simp

private lemma single_card (v : V) (hv : v ≠ 0) :
    (nonzeroDual.filter (fun f => f v = 0)).card = 2208 := by
  have h : LinearIndependent K (fun _ : Unit => v) := linearIndependent_unique_iff.mpr hv
  simpa using annihilator_card (fun _ : Unit => v) h

private lemma pair_card (u v : V) (hv : LinearIndependent K ![u,v]) :
    (nonzeroDual.filter (fun f => f u = 0 ∧ f v = 0)).card = 46 := by
  simpa [Fin.forall_fin_two] using annihilator_card ![u,v] hv

noncomputable def hits {ι : Type*} [Fintype ι] (v : ι → V) (f : D) : ℕ := by
  classical
  exact ∑ i, if f (v i) = 0 then 1 else 0

noncomputable def meeting {ι : Type*} [Fintype ι] (v : ι → V) : Finset D := by
  classical
  exact nonzeroDual.filter (fun f => ∃ i, f (v i) = 0)

lemma first_moment {ι : Type*} [Fintype ι] (v : ι → V)
    (hsize : Fintype.card ι = 105) (hnz : ∀ i, v i ≠ 0) :
    ∑ f ∈ nonzeroDual, hits v f = 231840 := by
  classical
  unfold hits
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_boole, single_card _ (hnz _)]
  simp [hsize]

lemma second_moment {ι : Type*} [Fintype ι] (v : ι → V)
    (hsize : Fintype.card ι = 105) (hnz : ∀ i, v i ≠ 0)
    (hind : ∀ i j, i ≠ j → LinearIndependent K ![v i,v j]) :
    ∑ f ∈ nonzeroDual, hits v f ^ 2 = 734160 := by
  classical
  have expand (f : D) : hits v f ^ 2 =
      ∑ i, ∑ j, (if f (v i) = 0 ∧ f (v j) = 0 then 1 else 0 : ℕ) := by
    unfold hits
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  have count (i j : ι) :
      (∑ f ∈ nonzeroDual, (if f (v i) = 0 ∧ f (v j) = 0 then 1 else 0 : ℕ)) =
        if i = j then 2208 else 46 := by
    rw [Finset.sum_boole]
    by_cases hij : i = j
    · subst j
      simpa using single_card (v i) (hnz i)
    · simpa [hij] using pair_card (v i) (v j) (hind i j hij)
  simp_rw [expand]
  rw [Finset.sum_comm]
  have inner (i : ι) :
      (∑ f ∈ nonzeroDual, ∑ j, (if f (v i) = 0 ∧ f (v j) = 0 then 1 else 0 : ℕ)) =
      6992 := by
    rw [Finset.sum_comm]
    simp_rw [count]
    have h := Finset.sum_erase_add (univ : Finset ι)
      (fun j => if i = j then (2208 : ℕ) else 46) (mem_univ i)
    have he : (∑ j ∈ (univ : Finset ι).erase i, (if i = j then (2208 : ℕ) else 46)) =
        104 * 46 := by
      trans ∑ j ∈ (univ : Finset ι).erase i, (46 : ℕ)
      · apply Finset.sum_congr rfl
        intro j hj
        simp [(Finset.mem_erase.mp hj).1.symm]
      · simp [Finset.card_erase_of_mem, hsize]
    rw [he, ite_eq_left rfl] at h
    omega
  simp_rw [inner]
  simp [hsize]

lemma meeting_bound {ι : Type*} [Fintype ι] (v : ι → V)
    (hsize : Fintype.card ι = 105) (hnz : ∀ i, v i ≠ 0)
    (hind : ∀ i j, i ≠ j → LinearIndependent K ![v i,v j]) :
    42883 * (meeting v).card ≥ 30240 * nonzeroDual.card := by
  classical
  have hz (f : D) (h : ¬ ∃ i, f (v i) = 0) : hits v f = 0 := by
    unfold hits
    push Not at h
    simp [h]
  have h1 : ∑ f ∈ meeting v, hits v f = 231840 := by
    rw [meeting, Finset.sum_filter]
    trans ∑ f ∈ nonzeroDual, hits v f
    · apply Finset.sum_congr rfl
      intro f _
      split_ifs with h
      · rfl
      · rw [hz f h]
    · exact first_moment v hsize hnz
  have h2 : ∑ f ∈ meeting v, hits v f ^ 2 = 734160 := by
    rw [meeting, Finset.sum_filter]
    trans ∑ f ∈ nonzeroDual, hits v f ^ 2
    · apply Finset.sum_congr rfl
      intro f _
      split_ifs with h
      · rfl
      · simp [hz f h]
    · exact second_moment v hsize hnz hind
  have hc := sq_sum_le_card_mul_sum_sq (s := meeting v) (f := hits v)
  rw [h1, h2] at hc
  change 231840 ^ 2 ≤ (meeting v).card * 734160 at hc
  rw [nonzeroDual_card]
  omega

private lemma dependent_of_annihilation (f : D) (hf : f ≠ 0) (u v w : V)
    (hu : f u = 0) (hv : f v = 0) (hw : f w = 0) :
    ¬ LinearIndependent K ![u,v,w] := by
  intro h
  have ht := h.span_eq_top_of_card_eq_finrank' (by simp)
  have hle : Submodule.span K (Set.range ![u,v,w]) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i <;> assumption
  rw [ht] at hle
  exact hf (LinearMap.ker_eq_top.mp (top_unique hle))

private theorem nonzero_of_pairwise {ι : Type*} [Fintype ι] (v : ι → V)
    (hsize : Fintype.card ι = 105)
    (hind : ∀ i j, i ≠ j → LinearIndependent K ![v i, v j]) (i : ι) :
    v i ≠ 0 := by
  let : Nontrivial ι :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hsize]; decide)
  obtain ⟨j, hji⟩ := exists_ne i
  exact (hind i j hji.symm).ne_zero (0 : Fin 2)

theorem incidence (A : I → V) (B : J → V) (C : L → V)
    [Fintype I] [Fintype J] [Fintype L]
    (hA : Fintype.card I = 105) (hB : Fintype.card J = 105) (hC : Fintype.card L = 105)
    (iA : ∀ i j, i ≠ j → LinearIndependent K ![A i,A j])
    (iB : ∀ i j, i ≠ j → LinearIndependent K ![B i,B j])
    (iC : ∀ i j, i ≠ j → LinearIndependent K ![C i,C j]) :
    ∃ i j l, ¬ LinearIndependent K ![A i,B j,C l] := by
  classical
  by_contra! H
  have a := meeting_bound A hA (nonzero_of_pairwise A hA iA) iA
  have b := meeting_bound B hB (nonzero_of_pairwise B hB iB) iB
  have c := meeting_bound C hC (nonzero_of_pairwise C hC iC) iC
  have point (f : D) (hf : f ∈ nonzeroDual) :
      (if ∃ i, f (A i) = 0 then 1 else 0 : ℕ) +
      (if ∃ j, f (B j) = 0 then 1 else 0 : ℕ) +
      (if ∃ l, f (C l) = 0 then 1 else 0 : ℕ) ≤ 2 := by
    split_ifs with ha hb hc <;> try omega
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    obtain ⟨l, hl⟩ := hc
    have hn : f ≠ 0 := by simpa [nonzeroDual] using hf
    exact (dependent_of_annihilation f hn _ _ _ hi hj hl (H i j l)).elim
  have sumle := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul] at sumle
  have hsum : (meeting A).card + (meeting B).card + (meeting C).card ≤ nonzeroDual.card * 2 := by
    simpa [meeting] using sumle
  rw [nonzeroDual_card] at a b c hsum
  omega

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ProjectiveIncidenceOverF47
