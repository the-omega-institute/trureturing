/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: none
   digest: Matroid subset ranks transfer the common-tip obstruction to arbitrary representations. -/

import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import D5.S3.Combinatorics.Matroids.Spikes.MoralesCommonTip

open Set Submodule Module

namespace MoralesMatroidBridge

section Representation

variable {E K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A column representation records independence on every subset of the ground set. -/
def Represents (M : Matroid E) (v : E → V) : Prop :=
  ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn K v X

theorem finrank_span_image_eq_ncard {v : E → V} {I : Set E} (hI : I.Finite)
    (hv : LinearIndepOn K v I) : finrank K (span K (v '' I)) = I.ncard := by
  let := hI.fintype
  rw [← Set.range_domRestrict]
  exact (finrank_span_eq_card hv).trans (Set.toFinset_card I).symm |>.trans
    (Set.ncard_eq_toFinset_card' I).symm

/-- A matroid basis of a subset spans exactly the same column space as the subset. -/
theorem Represents.span_eq_of_isBasis {M : Matroid E} {v : E → V}
    (hv : Represents (K := K) M v) {I X : Set E} (hI : M.IsBasis I X) :
    span K (v '' I) = span K (v '' X) := by
  have ⟨hIndep, hIX, hMax⟩ := (M.isBasis_iff hI.subset_ground).mp hI
  refine le_antisymm (span_mono (image_mono hIX)) (span_le.mpr ?_)
  rintro _ ⟨e, he, rfl⟩
  by_contra heSpan
  have hJX := insert_subset he hIX
  have hJ := (hv _ (hJX.trans hI.subset_ground)).mpr
    (((hv _ hIndep.subset_ground).mp hIndep).insert heSpan)
  exact heSpan (subset_span ⟨e, hMax _ hJ (subset_insert e I) hJX ▸ mem_insert e I, rfl⟩)

/-- Finite matroid rank equals the dimension of the corresponding column span. -/
theorem Represents.finrank_span_image {M : Matroid E} {v : E → V}
    (hv : Represents (K := K) M v) {X : Set E} (hX : X ⊆ M.E) (hFin : X.Finite) :
    finrank K (span K (v '' X)) = (M.eRk X).toNat := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X hX
  have hIFin := hFin.subset hI.subset
  rw [← hv.span_eq_of_isBasis hI,
    finrank_span_image_eq_ncard hIFin ((hv I hI.indep.subset_ground).mp hI.indep),
    ← hI.encard_eq_eRk, Set.ncard]

/-- The vector matroid of a finite column family has the full index type as its ground set. -/
noncomputable def columnMatroid [Finite E] (v : E → V) : Matroid E :=
  (IndepMatroid.ofFinite (Set.finite_univ : (univ : Set E).Finite)
    (LinearIndepOn K v)
    (by simp)
    (fun {_ _} hJ hIJ => hJ.mono hIJ)
    (by
      intro I J hI hJ hIJ
      by_contra! hNoAugment
      have hSpan : span K (v '' J) ≤ span K (v '' I) := span_le.mpr (by
        rintro _ ⟨e, heJ, rfl⟩
        by_contra heSpan
        have heI : e ∉ I := fun heI => heSpan (subset_span ⟨e, heI, rfl⟩)
        exact hNoAugment e heJ heI (hI.insert heSpan))
      let : Module.Finite K (span K (v '' I)) :=
        Module.Finite.span_of_finite K (I.toFinite.image v)
      have hDim := Submodule.finrank_mono hSpan
      rw [finrank_span_image_eq_ncard J.toFinite hJ,
        finrank_span_image_eq_ncard I.toFinite hI] at hDim
      exact (not_lt_of_ge hDim) hIJ)
    (fun {_} _ => subset_univ _)).matroid

@[simp] theorem columnMatroid_ground [Finite E] (v : E → V) :
    (columnMatroid (K := K) v).E = univ := rfl

theorem columnMatroid_represents [Finite E] (v : E → V) :
    Represents (K := K) (columnMatroid (K := K) v) v :=
  fun _ _ => IndepMatroid.matroid_indep_iff

end Representation

abbrev Leg := Fin 3 × Bool
abbrev Endpoint := Leg × Bool

def fullLeg (i : Leg) : Set Endpoint := {(i, false), (i, true)}

def allA : Leg ↪ Endpoint := ⟨fun i => (i, false), fun _ _ h => congrArg Prod.fst h⟩
def allB : Leg ↪ Endpoint := ⟨fun i => (i, true), fun _ _ h => congrArg Prod.fst h⟩

/-- Choose the first endpoint on pair `j` and the second endpoint elsewhere. -/
def switch (j : Fin 3) : Leg ↪ Endpoint :=
  ⟨fun i => (i, if i.1 = j then false else true), fun _ _ h => congrArg Prod.fst h⟩

/-- Exactly the subset ranks consumed by the common-tip argument, including total rank. -/
structure EndpointRanks (rank : Set Endpoint → ℕ) : Prop where
  one : ∀ i, rank (fullLeg i) = 2
  pair : ∀ i j, i ≠ j → rank (fullLeg i ∪ fullLeg j) = 3
  triple : ∀ i, i ≠ (0, false) → i ≠ (0, true) →
    rank ((fullLeg (0, false) ∪ fullLeg (0, true)) ∪ fullLeg i) = 4
  endpoint : ∀ i j, i ≠ j → ∀ e : Bool, rank (fullLeg j ∪ {(i, e)}) = 3
  total : rank univ = 6

section Characteristic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem ringChar_eq_two_of_endpointRanks {M : Matroid Endpoint} (hGround : M.E = univ)
    {v : Endpoint → V} (hv : Represents (K := K) M v)
    (hRanks : EndpointRanks (fun X => (M.eRk X).toNat))
    (hB : M.Indep (range allB)) (hA : ¬ M.Indep (range allA))
    (hSwitch : ∀ j, ¬ M.Indep (range (switch j))) : ringChar K = 2 := by
  have hSub (X : Set Endpoint) : X ⊆ M.E := hGround ▸ subset_univ X
  have hDim (X : Set Endpoint) := hv.finrank_span_image (hSub X) X.toFinite
  let a := v ∘ allA
  let b := v ∘ allB
  have hLeg (i : Leg) : span K (v '' fullLeg i) = MoralesCommonTip.leg K (a i) (b i) := by
    change span K (v '' fullLeg i) = span K {v (i, false), v (i, true)}
    simp [fullLeg]
  have hLegRanks : MoralesCommonTip.LegRanks K a b (0, false) (0, true) := by
    constructor
    · intro i
      rw [← hLeg i]
      exact (hDim _).trans (hRanks.one i)
    · intro i j hij
      rw [← hLeg i, ← hLeg j, ← Submodule.span_union, ← Set.image_union]
      exact (hDim _).trans (hRanks.pair i j hij)
    · intro i hp hq
      rw [← hLeg (0, false), ← hLeg (0, true), ← hLeg i,
        ← Submodule.span_union, ← Set.image_union, ← Submodule.span_union, ← Set.image_union]
      exact (hDim _).trans (hRanks.triple i hp hq)
    · intro i j hij
      constructor
      · change finrank K (MoralesCommonTip.leg K (a j) (b j) ⊔ span K {v (i, false)} :
            Submodule K V) = 3
        rw [← hLeg j, ← Set.image_singleton (f := v) (a := (i, false)), ← Submodule.span_union, ← Set.image_union]
        exact (hDim _).trans (hRanks.endpoint i j hij false)
      · change finrank K (MoralesCommonTip.leg K (a j) (b j) ⊔ span K {v (i, true)} :
            Submodule K V) = 3
        rw [← hLeg j, ← Set.image_singleton (f := v) (a := (i, true)), ← Submodule.span_union, ← Set.image_union]
        exact (hDim _).trans (hRanks.endpoint i j hij true)
  have hIndep (f : Leg ↪ Endpoint) :
      M.Indep (range f) ↔ LinearIndependent K (v ∘ f) :=
    (hv _ (hSub _)).trans (linearIndepOn_range_iff f.injective v)
  have hb : LinearIndependent K b := (hIndep allB).mp hB
  have hAllDim : finrank K (span K (range v)) = 6 := by
    rw [← Set.image_univ]
    exact (hDim univ).trans hRanks.total
  have hBDim : finrank K (span K (range b)) = 6 := by
    simpa using finrank_span_eq_card hb
  have hBSpan : span K (range b) = span K (range v) := by
    let : Module.Finite K (span K (range v)) :=
      Module.Finite.span_of_finite K (Set.finite_range v)
    apply Submodule.eq_of_le_of_finrank_le
    · exact span_mono (range_comp_subset_range _ _)
    · rw [hAllDim, hBDim]
  refine MoralesCommonTip.ringChar_eq_two_of_leg_ranks hLegRanks hb ?_ ?_
    ((hIndep allA).not.mp hA)
  · intro i
    rw [hBSpan]
    exact subset_span (mem_range_self (allA i))
  · intro j
    have hEq : v ∘ switch j = (fun i => if i.1 = j then a i else b i) := by
      funext i
      by_cases hi : i.1 = j <;> simp [switch, Function.Embedding.coeFn_mk, hi] <;> rfl
    rw [← hEq]
    exact (hIndep (switch j)).not.mp (hSwitch j)

end Characteristic
end MoralesMatroidBridge
