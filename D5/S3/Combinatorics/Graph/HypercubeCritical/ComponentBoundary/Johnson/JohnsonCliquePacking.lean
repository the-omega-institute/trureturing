/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Johnson/JohnsonCliquePacking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: none
   digest: Johnson clique structure bounds tetrahedral cliques on nine labels. -/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.ByContra

/-! The star-or-top dichotomy for Johnson cliques and its tetrahedral packing bound. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking

open Finset

/-- A family of at least two distinct `(k + 1)`-sets whose distinct members
intersect in exactly `k` labels has a common `k`-set or lies in a common
`(k + 2)`-set. -/
public theorem johnson_clique_dichotomy {α : Type*} [DecidableEq α]
    (k : ℕ) (F : Finset (Finset α))
    (hsize : ∀ t ∈ F, t.card = k + 1)
    (hpair : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).card = k)
    (hmany : 1 < F.card) :
    (∃ I : Finset α, I.card = k ∧ ∀ t ∈ F, I ⊆ t) ∨
      (∃ U : Finset α, U.card = k + 2 ∧ ∀ t ∈ F, t ⊆ U) := by
  classical
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp hmany
  let I := A ∩ B
  let U := A ∪ B
  have hI : I.card = k := hpair A hA B hB hAB
  have hU : U.card = k + 2 := by
    have hcount := card_union_add_card_inter A B
    change U.card + I.card = A.card + B.card at hcount
    rw [hI, hsize A hA, hsize B hB] at hcount
    omega
  by_cases hstar : ∀ t ∈ F, I ⊆ t
  · exact Or.inl ⟨I, hI, hstar⟩
  · obtain ⟨C, hC⟩ := not_forall.mp hstar
    obtain ⟨hCF, hnIC⟩ := not_imp.mp hC
    have hlocal (t : Finset α) (ht : t ∈ F) (hnIt : ¬ I ⊆ t) :
        t ⊆ U ∧ (t ∩ I).card < k := by
      have htA : t ≠ A := by
        rintro rfl
        exact hnIt inter_subset_left
      have htB : t ≠ B := by
        rintro rfl
        exact hnIt inter_subset_right
      have htAc : (t ∩ A).card = k := hpair t ht A hA htA
      have htBc : (t ∩ B).card = k := hpair t ht B hB htB
      have htcard := hsize t ht
      have htIlt : (t ∩ I).card < k := by
        by_contra! hge
        have heq : t ∩ I = I :=
          eq_of_subset_of_card_le inter_subset_right (by omega)
        apply hnIt
        intro x hx
        exact (mem_inter.mp (heq.symm ▸ hx)).1
      have hcount : (t ∩ U).card + (t ∩ I).card =
          (t ∩ A).card + (t ∩ B).card := by
        dsimp only [U, I]
        rw [inter_union_distrib_left, inter_inter_distrib_left]
        exact card_union_add_card_inter (t ∩ A) (t ∩ B)
      have hfull : t ∩ U = t :=
        eq_of_subset_of_card_le inter_subset_left (by omega)
      refine ⟨?_, htIlt⟩
      intro x hx
      exact (mem_inter.mp (hfull.symm ▸ hx)).2
    obtain ⟨hCU, hCIlt⟩ := hlocal C hCF hnIC
    refine Or.inr ⟨U, hU, ?_⟩
    intro D hD
    by_cases hID : I ⊆ D
    · by_contra hnDU
      have hIsub : I ⊆ D ∩ U := by
        intro x hx
        exact mem_inter.mpr ⟨hID hx, mem_union.mpr (Or.inl (mem_inter.mp hx).1)⟩
      have hDcard := hsize D hD
      have hcap : (D ∩ U).card ≤ I.card := by
        by_contra! hlarge
        have hfull : D ∩ U = D :=
          eq_of_subset_of_card_le inter_subset_left (by omega)
        apply hnDU
        intro x hx
        exact (mem_inter.mp (hfull.symm ▸ hx)).2
      have hDI : D ∩ U = I := (eq_of_subset_of_card_le hIsub hcap).symm
      have hCD : C ≠ D := by
        intro heq
        apply hnIC
        rw [heq]
        exact hID
      have hmeet : C ∩ D = C ∩ I := by
        calc
          C ∩ D = C ∩ (D ∩ U) := by
            ext x
            simp only [mem_inter]
            constructor
            · rintro ⟨hxC, hxD⟩
              exact ⟨hxC, hxD, hCU hxC⟩
            · rintro ⟨hxC, hxD, _⟩
              exact ⟨hxC, hxD⟩
          _ = C ∩ I := congrArg (fun t : Finset α => C ∩ t) hDI
      have hCDcard := hpair C hCF D hD hCD
      rw [hmeet] at hCDcard
      omega
    · exact (hlocal D hD hID).1

/-- On nine labels, a family of tetrahedra whose distinct members share
exactly a triangular facet has at most six members. The common-five-set
branch of the Johnson dichotomy has at most five members. -/
public theorem nine_label_tetrahedral_packing (F : Finset (Finset (Fin 9)))
    (hsize : ∀ t ∈ F, t.card = 4)
    (hpair : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).card = 3) :
    F.card ≤ 6 := by
  classical
  by_cases hsmall : F.card ≤ 1
  · omega
  · obtain ⟨I, hI, hcontains⟩ | ⟨U, hU, hcontained⟩ :=
      johnson_clique_dichotomy 3 F hsize hpair (by omega)
    · let f : Finset (Fin 9) → Finset (Fin 9) := fun t => t \ I
      have hinj : Set.InjOn f (F : Set (Finset (Fin 9))) := by
        intro s hs t ht hst
        have hIs := hcontains s (mem_coe.mp hs)
        have hIt := hcontains t (mem_coe.mp ht)
        change s \ I = t \ I at hst
        calc
          s = (s \ I) ∪ I := (sdiff_union_of_subset hIs).symm
          _ = (t \ I) ∪ I := congrArg (fun r : Finset (Fin 9) => r ∪ I) hst
          _ = t := sdiff_union_of_subset hIt
      have himage : F.image f ⊆ ((univ : Finset (Fin 9)) \ I).powersetCard 1 := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
        apply mem_powersetCard.mpr
        constructor
        · intro x hx
          exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
        · change (t \ I).card = 1
          rw [card_sdiff_of_subset (hcontains t ht), hsize t ht, hI]
      calc
        F.card = (F.image f).card := (card_image_of_injOn hinj).symm
        _ ≤ (((univ : Finset (Fin 9)) \ I).powersetCard 1).card :=
          card_le_card himage
        _ = 6 := by
          rw [card_powersetCard, card_sdiff_of_subset (subset_univ I),
            card_fin, hI, Nat.choose_one_right]
    · have hsub : F ⊆ U.powersetCard 4 := by
        intro t ht
        exact mem_powersetCard.mpr ⟨hcontained t ht, hsize t ht⟩
      have hbound : F.card ≤ 5 := by
        calc
          F.card ≤ (U.powersetCard 4).card := card_le_card hsub
          _ = 5 := by
            rw [card_powersetCard, hU]
            decide
      omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Johnson.JohnsonCliquePacking
