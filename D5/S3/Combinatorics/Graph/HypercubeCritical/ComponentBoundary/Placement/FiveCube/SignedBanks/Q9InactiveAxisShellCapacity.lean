import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourMixedSlack

/-! The two inactive free axes translate a subset of a distance-four
shell to two sets. Their overlap consists of the antipode and the one
double flip exactly when both inactive axes occur among the shell indices. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9InactiveAxisShellCapacity

open Finset
open scoped symmDiff
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open private agreement mem_agreement from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
open private shellWord agreement_shellWord exists_shellCoordinates from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourMixedSlack

private abbrev Axes := Finset (Fin 5)

private def flipIndex (i u : Fin 5) : Axes := ({u} : Axes) ∆ {i}

private theorem index_injective (i : Fin 5) : Function.Injective (flipIndex i) := by
  intro u v h
  have h' := congrArg (fun S : Axes => S ∆ ({i} : Axes)) h
  exact singleton_injective (by simpa [flipIndex, symmDiff_symmDiff_cancel_right] using h')

private theorem flipIndex_overlap :
    ∀ i j u v : Fin 5, i ≠ j →
      (flipIndex i u = flipIndex j v ↔ (u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by
  decide +kernel

private theorem translated_overlap (I : Axes) {i j : Fin 5} (hij : i ≠ j) :
    (I.image (flipIndex i) ∩ I.image (flipIndex j)).card =
      if i ∈ I ∧ j ∈ I then 2 else 0 := by
  have h (S : Axes) :
      S ∈ I.image (flipIndex i) ∩ I.image (flipIndex j) ↔
        i ∈ I ∧ j ∈ I ∧ (S = ∅ ∨ S = flipIndex i j) := by
    constructor
    · intro hs
      obtain ⟨hu, hv⟩ := mem_inter.mp hs
      obtain ⟨u, huI, hu⟩ := mem_image.mp hu
      obtain ⟨v, hvI, hv⟩ := mem_image.mp hv
      rcases (flipIndex_overlap i j u v hij).mp (hu.trans hv.symm) with he | he
      · obtain ⟨rfl, rfl⟩ := he
        exact ⟨huI, hvI, Or.inl (by simpa [flipIndex] using hu.symm)⟩
      · obtain ⟨rfl, rfl⟩ := he
        exact ⟨hvI, huI, Or.inr hu.symm⟩
    · rintro ⟨hi, hj, hS | hS⟩
      · subst S
        apply mem_inter.mpr
        exact ⟨mem_image.mpr ⟨i, hi, by simp [flipIndex]⟩,
          mem_image.mpr ⟨j, hj, by simp [flipIndex]⟩⟩
      · subst S
        apply mem_inter.mpr
        exact ⟨mem_image.mpr ⟨j, hj, rfl⟩,
          mem_image.mpr ⟨i, hi, symmDiff_comm _ _⟩⟩
  by_cases hI : i ∈ I ∧ j ∈ I
  · have hS : I.image (flipIndex i) ∩ I.image (flipIndex j) =
        ({∅, flipIndex i j} : Finset Axes) := by
      ext S
      simp [h, hI]
    have hne : (∅ : Axes) ≠ flipIndex i j := by
      intro he
      exact hij (singleton_injective (symmDiff_eq_empty.mp he.symm)).symm
    rw [hS, card_pair hne, ite_eq_left hI]
  · have hS : I.image (flipIndex i) ∩ I.image (flipIndex j) = ∅ := by
      ext S
      rw [h]
      simp only [notMem_empty, iff_false]
      tauto
    rw [hS, card_empty, ite_eq_right hI]

private theorem agreement_flip (a x : Q 5) (i : Fin 5) :
    agreement a (flip x i) = agreement a x ∆ {i} := by
  ext j
  by_cases h : j = i
  · subst j
    cases ha : a i <;> cases hx : x i <;>
      simp [mem_agreement, mem_symmDiff, BalancedCriticalSpectrum.flip, ha, hx]
  · simp [mem_agreement, mem_symmDiff, BalancedCriticalSpectrum.flip, h]

/-- Two inactive flips exclude (2|L|) positions from a distance-four
shell, with a loss of two precisely when both inactive-axis leaves are
present. This counts the union of the two translated sets. -/
theorem card_inactive_union (a : Q 5) (L : Finset (Q 5))
    (hL : ∀ x ∈ L, hammingDist a x = 4) {i j : Fin 5} (hij : i ≠ j) :
    ((L.image (fun x => flip x i) ∪ L.image (fun x => flip x j))).card =
      2 * L.card - (if shellWord a i ∈ L ∧ shellWord a j ∈ L then 2 else 0) := by
  obtain ⟨I, rfl⟩ := exists_shellCoordinates a L hL
  have htranslate (k : Fin 5) :
      (((I.map (shellWord a)).image (fun x => flip x k)).map (agreement a).toEmbedding) =
        I.image (flipIndex k) := by
    rw [map_eq_image, map_eq_image, image_image, image_image]
    congr 1
    funext u
    change agreement a (flip (shellWord a u) k) = flipIndex k u
    rw [agreement_flip, agreement_shellWord]
    rfl
  have hi : shellWord a i ∈ I.map (shellWord a) ↔ i ∈ I := by simp
  have hj : shellWord a j ∈ I.map (shellWord a) ↔ j ∈ I := by simp
  rw [← card_map (agreement a).toEmbedding, map_union, htranslate, htranslate, card_map]
  simp only [hi, hj]
  have hn := card_union_add_card_inter (I.image (flipIndex i)) (I.image (flipIndex j))
  rw [translated_overlap I hij, card_image_of_injective _ (index_injective i),
    card_image_of_injective _ (index_injective j)] at hn
  omega

#print axioms card_inactive_union

end Q9InactiveAxisShellCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
