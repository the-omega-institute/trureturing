/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: none
   digest: An orientable twelve-element rank-six matroid admits representations only in characteristic two. -/

import D5.S3.Combinatorics.Matroids.Spikes.MoralesTipDeletion
import D5.S3.Combinatorics.Matroids.Spikes.MoralesSupport
import D5.S3.Combinatorics.Matroids.Spikes.MoralesCertificate
import Mathlib.LinearAlgebra.Matrix.Nonsingular

open Set

namespace MoralesTipDeletion

open MoralesMatroidBridge
open Morales (F16)

private def boolIndex : Bool ≃ Fin 2 where
  toFun b := ⟨b.toNat, by cases b <;> decide⟩
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- The orientation certificate orders columns as a₁, b₁, …, a₆, b₆. -/
noncomputable def endpointEquiv : Endpoint ≃ Morales.Endpoint :=
  (Equiv.prodCongr legEquiv boolIndex).trans finProdFinEquiv

/-- The orientation certificate and the characteristic proof use the same F16 columns. -/
theorem columns_eq_orientation_columns (e : Endpoint) (r : Fin 6) :
    columns e r = Morales.columns Morales.alpha r (endpointEquiv e) := by
  rcases e with ⟨i, b⟩
  have hVal : (endpointEquiv (i, b)).val = (legIndex i).val * 2 + b.toNat := by
    change b.toNat + 2 * (legIndex i).val = _
    omega
  have hBit : b.toNat < 2 := by cases b <;> decide
  have hLeg : Morales.leg (endpointEquiv (i, b)) = (legIndex i).val := by
    unfold Morales.leg
    rw [hVal]
    omega
  have hEnd : (endpointEquiv (i, b)).val % 2 = b.toNat := by
    rw [hVal]
    omega
  unfold Morales.columns
  rw [hLeg, hEnd]
  by_cases hr : r = 5
  · subst r
    cases b <;> simp [first, second, tip, parameter, Morales.alpha]
  · have hSmall : r.val < 5 := by
      have hne : r.val ≠ 5 := fun h => hr (Fin.ext h)
      omega
    rw [ite_eq_left hSmall]
    have hFirst : first (legIndex i) r =
        (if (legIndex i).val = 5 then -1 else if (legIndex i).val = r.val then 1 else 0) := by
      by_cases hi : (legIndex i).val = 5
      · have hj : legIndex i = 5 := Fin.ext hi
        simp [first, hj, hr, Ne.symm hr]
      · have hj : legIndex i ≠ 5 := fun h => hi (congrArg Fin.val h)
        simp [first, hj, hr, hi, Fin.ext_iff]
    cases b
    · exact hFirst
    · change second (legIndex i) r = _
      simp [second, tip, hr, hFirst]

/-- The certified chirotope is nonzero exactly on the ordered bases of the concrete matroid. -/
theorem chi_ne_zero_iff_isBase (x : Fin 6 ↪ Endpoint) :
    Morales.chi (endpointEquiv ∘ x) ≠ 0 ↔ matroid.IsBase (range x) := by
  have hCol : (Morales.minor Morales.alpha (endpointEquiv ∘ x)).col = columns ∘ x := by
    funext i r
    exact (columns_eq_orientation_columns (x i) r).symm
  have hx : range x ⊆ matroid.E := by rw [ground]; exact subset_univ _
  have hCard : (range x).encard = 6 := by
    rw [x.injective.encard_range]
    simp
  have hRank : matroid.eRank = 6 := by
    rw [← allB_isBase.encard_eq_eRank, allB.injective.encard_range]
    simp
  rw [Morales.minor_support, ← Matrix.nonsingular_iff_det_ne_zero,
    ← Matrix.linearIndependent_col_iff, hCol,
    ← linearIndepOn_range_iff x.injective columns, ← represents _ hx]
  refine ⟨fun h => h.isBase_of_eRk_ge (finite_range _) ?_, Matroid.IsBase.indep⟩
  rw [h.eRk_eq_encard, hCard, hRank]

end MoralesTipDeletion

open Set
open MoralesMatroidBridge (Endpoint Represents allB)
open MoralesTipDeletion (endpointEquiv)
open Morales (F16)

universe u v

namespace MoralesTipDeletion

/-- A twelve-element orientable matroid of rank six represented over the explicit
sixteen-element field. Every field representing it has characteristic two.
The chirotope takes a six-tuple as a list in its original order. -/
theorem exists_twelve_element_rank_six_orientable :
    ∃ M : Matroid Endpoint,
      M.E = univ ∧ M.E.encard = 12 ∧ M.eRank = 6 ∧
      Fintype.card F16 = 16 ∧
      (∃ w : Endpoint → (Fin 6 → F16), Represents (K := F16) M w) ∧
      (∃ χ : List Endpoint → ℤ,
        (∃ x : Fin 6 → Endpoint, χ (List.ofFn x) ≠ 0) ∧
        (∀ x : Fin 6 → Endpoint, Morales.IsSign (χ (List.ofFn x))) ∧
        (∀ (p : List Endpoint) (a b : Endpoint) (r : List Endpoint),
          (p ++ a :: b :: r).length = 6 →
          χ (p ++ a :: b :: r) = -χ (p ++ b :: a :: r)) ∧
        (∀ x : Fin 6 → Endpoint, χ (List.ofFn x) ≠ 0 ↔ M.IsBase (range x)) ∧
        (∀ (x : Fin 4 → Endpoint) (a b c d : Endpoint),
          let p y z := χ (List.ofFn x ++ [y, z])
          Morales.Balanced [p a b * p c d, -(p a c * p b d), p a d * p b c])) ∧
      (∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
        (w : Endpoint → V), Represents (K := K) M w → ringChar K = 2) := by
  have hRank : matroid.eRank = 6 := by
    rw [← allB_isBase.encard_eq_eRank, allB.injective.encard_range]
    simp
  refine ⟨matroid, ground, ?_, hRank, F16.card, ⟨columns, represents⟩, ?_, ?_⟩
  · rw [ground, encard_univ, ENat.card_eq_coe_fintype_card]
    rfl
  · let χ (l : List Endpoint) := Morales.chiList (l.map endpointEquiv)
    have hχ (x : Fin 6 → Endpoint) : χ (List.ofFn x) = Morales.chi (endpointEquiv ∘ x) := by
      simp only [χ, Morales.chi, List.map_ofFn]
    refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := Morales.nonzero
      refine ⟨endpointEquiv.symm ∘ x, ?_⟩
      rw [hχ]
      simpa [Function.comp_def] using hx
    · intro x
      rw [hχ]
      exact Morales.chi_range _
    · intro p a b r _
      simpa only [χ, List.map_append, List.map_cons] using
        Morales.chi_adjacent (p.map endpointEquiv) (endpointEquiv a)
          (endpointEquiv b) (r.map endpointEquiv)
    · intro x
      by_cases hinj : Function.Injective x
      · rw [hχ]
        exact chi_ne_zero_iff_isBase ⟨x, hinj⟩
      · have hzero : χ (List.ofFn x) = 0 := by
          rw [hχ]
          exact Morales.chi_repeated (fun h =>
            hinj ((List.nodup_ofFn.mp h).of_comp))
        have hnotBase : ¬ matroid.IsBase (range x) := by
          intro hBase
          have hCard : (x '' (univ : Set (Fin 6))).encard = (univ : Set (Fin 6)).encard := by
            rw [image_univ, hBase.encard_eq_eRank, hRank]
            simp
          have hFinite : (univ : Set (Fin 6)).Finite := finite_univ
          exact hinj (injOn_univ.mp (hFinite.injOn_of_encard_image_eq hCard))
        exact ⟨fun h => (h hzero).elim, fun h => (hnotBase h).elim⟩
    · intro x a b c d
      simpa only [χ, List.map_append, List.map_cons, List.map_nil, List.map_ofFn] using
        Morales.three_term (endpointEquiv ∘ x) (endpointEquiv a) (endpointEquiv b)
          (endpointEquiv c) (endpointEquiv d)
  · intro K _ V _ _ w hw
    exact ringChar_eq_two hw

end MoralesTipDeletion
