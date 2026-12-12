/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/OrderedSubsets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/OrderedSubsets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered row and column subsets regroup into child blocks. -/

import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.TreeModel
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section

set_option autoImplicit false

open Finset

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {d k : ℕ} {n a : Fin d → ℕ}

def indexFiber (n : Fin d → ℕ) (s : Finset (Fin (∑ i, n i))) (i : Fin d) :
    Finset (Fin (n i)) :=
  univ.filter fun j => finSigmaFinEquiv ⟨i, j⟩ ∈ s

@[simp] theorem mem_indexFiber {s : Finset (Fin (∑ i, n i))} {i : Fin d}
    {j : Fin (n i)} : j ∈ indexFiber n s i ↔ finSigmaFinEquiv ⟨i, j⟩ ∈ s := by
  simp [indexFiber]

def orderedImage {N : ℕ} (u : Fin k ↪o Fin N) : Finset (Fin N) :=
  univ.map u.toEmbedding

@[simp] theorem mem_orderedImage {N : ℕ} {u : Fin k ↪o Fin N} {x : Fin N} :
    x ∈ orderedImage u ↔ x ∈ Set.range u := by
  simp [orderedImage, Set.mem_range]

theorem orderedImage_injective {N : ℕ} : Function.Injective
    (orderedImage : (Fin k ↪o Fin N) → Finset (Fin N)) := by
  intro u v h
  apply Set.powersetCard.ofFinEmbEquiv.injective
  apply Subtype.ext
  exact h

def regroup (h : (∑ i, a i) = k) : Fin k ≃ Σ i, Fin (a i) :=
  (finCongr h.symm).trans finSigmaFinEquiv.symm

private theorem index_lt_of_child_lt {i j : Fin d} (h : i < j)
    (x : Fin (n i)) (y : Fin (n j)) :
    finSigmaFinEquiv ⟨i, x⟩ < finSigmaFinEquiv ⟨j, y⟩ := by
  change (finSigmaFinEquiv ⟨i, x⟩).val < (finSigmaFinEquiv ⟨j, y⟩).val
  simp only [finSigmaFinEquiv_apply]
  have hsum : (∑ l : Fin i.val, n (Fin.castLE i.isLt.le l)) + n i ≤
      ∑ l : Fin j.val, n (Fin.castLE j.isLt.le l) := by
    calc
      _ = ∑ l : Fin (i.val + 1), n (Fin.castLE i.isLt l) := by
        rw [Fin.sum_univ_castSucc]
        rfl
      _ ≤ _ := by
        let e : Fin (i.val + 1) ↪ Fin j.val := ⟨Fin.castLE h, Fin.castLE_injective h⟩
        calc
          _ = ∑ l ∈ univ.map e, n (Fin.castLE j.isLt.le l) := by rw [Finset.sum_map]; rfl
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact (Nat.add_lt_add_left x.isLt _).trans_le (hsum.trans (Nat.le_add_right ..))

private theorem index_lt_same_child {i : Fin d} {x y : Fin (n i)} (h : x < y) :
    finSigmaFinEquiv ⟨i, x⟩ < finSigmaFinEquiv ⟨i, y⟩ := by
  change (finSigmaFinEquiv ⟨i, x⟩).val < (finSigmaFinEquiv ⟨i, y⟩).val
  change x.val < y.val at h
  simpa only [finSigmaFinEquiv_apply, Nat.add_lt_add_iff_left] using h

private theorem index_lt_cases {x y : Σ i, Fin (a i)}
    (h : finSigmaFinEquiv x < finSigmaFinEquiv y) :
    x.1 < y.1 ∨ ∃ hxy : x.1 = y.1, hxy ▸ x.2 < y.2 := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl hij
  · refine Or.inr ⟨rfl, ?_⟩
    change (finSigmaFinEquiv ⟨i, x⟩).val < (finSigmaFinEquiv ⟨i, y⟩).val at h
    change x.val < y.val
    simpa only [finSigmaFinEquiv_apply, Nat.add_lt_add_iff_left] using h
  · exact (lt_asymm h (index_lt_of_child_lt hji y x)).elim

def assemble (h : (∑ i, a i) = k) (u : ∀ i, Fin (a i) ↪o Fin (n i)) :
    Fin k ↪o Fin (∑ i, n i) :=
  OrderEmbedding.ofStrictMono
    (fun j => finSigmaFinEquiv ⟨(regroup h j).1, u _ (regroup h j).2⟩) (by
      intro x y hxy
      have hlt : finSigmaFinEquiv (regroup h x) < finSigmaFinEquiv (regroup h y) := by
        change (regroup h x |> finSigmaFinEquiv).val < (regroup h y |> finSigmaFinEquiv).val
        simpa [regroup] using hxy
      rcases index_lt_cases hlt with hchild | ⟨he, hlocal⟩
      · exact index_lt_of_child_lt hchild _ _
      · change finSigmaFinEquiv ⟨(regroup h x).1, u _ (regroup h x).2⟩ <
          finSigmaFinEquiv ⟨(regroup h y).1, u _ (regroup h y).2⟩
        generalize regroup h x = l at he hlocal ⊢
        generalize regroup h y = r at he hlocal ⊢
        rcases l with ⟨i, l⟩
        rcases r with ⟨j, r⟩
        change i = j at he
        subst j
        exact index_lt_same_child ((u i).strictMono hlocal))

theorem assemble_apply (h : (∑ i, a i) = k)
    (u : ∀ i, Fin (a i) ↪o Fin (n i)) (j : Fin k) :
    finSigmaFinEquiv.symm (assemble h u j) = ⟨(regroup h j).1, u _ (regroup h j).2⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

@[simp] theorem indexFiber_assemble (h : (∑ i, a i) = k)
    (u : ∀ i, Fin (a i) ↪o Fin (n i)) (i : Fin d) :
    indexFiber n (orderedImage (assemble h u)) i = orderedImage (u i) := by
  ext j
  simp only [mem_indexFiber, mem_orderedImage, Set.mem_range]
  constructor
  · rintro ⟨l, hl⟩
    have he := (assemble_apply h u l).symm.trans (congrArg finSigmaFinEquiv.symm hl)
    rw [Equiv.symm_apply_apply] at he
    rcases hreg : regroup h l with ⟨i', x⟩
    rw [hreg] at he
    have hi : i' = i := congrArg Sigma.fst he
    subst i'
    exact ⟨x, eq_of_heq (Sigma.ext_iff.mp he).2⟩
  · rintro ⟨l, rfl⟩
    refine ⟨(regroup h).symm ⟨i, l⟩, finSigmaFinEquiv.symm.injective ?_⟩
    rw [assemble_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem sum_card_indexFiber (s : Finset (Fin (∑ i, n i))) :
    (∑ i, (indexFiber n s i).card) = s.card := by
  classical
  have h : (univ.sigma (indexFiber n s)).map finSigmaFinEquiv.toEmbedding = s := by
    ext j
    rw [← finSigmaFinEquiv.apply_symm_apply j]
    rcases finSigmaFinEquiv.symm j with ⟨i, l⟩
    simp
  calc
    _ = ((univ.sigma (indexFiber n s)).map finSigmaFinEquiv.toEmbedding).card := by
      rw [Finset.card_map, Finset.card_sigma]
    _ = _ := congrArg Finset.card h

def localOrder (s : Finset (Fin (∑ i, n i))) (i : Fin d) :
    Fin (indexFiber n s i).card ↪o Fin (n i) :=
  (indexFiber n s i).orderEmbOfFin rfl

@[simp] theorem orderedImage_localOrder (s : Finset (Fin (∑ i, n i))) (i : Fin d) :
    orderedImage (localOrder s i) = indexFiber n s i := by
  simp [orderedImage, localOrder]

theorem eq_assemble_of_fibers (u : Fin k ↪o Fin (∑ i, n i)) (h : (∑ i, a i) = k)
    (v : ∀ i, Fin (a i) ↪o Fin (n i))
    (hv : ∀ i, orderedImage (v i) = indexFiber n (orderedImage u) i) :
    u = assemble h v := by
  apply orderedImage_injective
  ext j
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  rw [← mem_indexFiber, ← hv, ← indexFiber_assemble h v, mem_indexFiber]

theorem orderedImage_card {N : ℕ} (u : Fin k ↪o Fin N) : (orderedImage u).card = k := by
  simp [orderedImage]

theorem sum_card_orderedImage (u : Fin k ↪o Fin (∑ i, n i)) :
    (∑ i, (indexFiber n (orderedImage u) i).card) = k :=
  (sum_card_indexFiber _).trans (orderedImage_card u)

def prefixOrder {a b : ℕ} (h : a ≤ b) : Fin a ↪o Fin b :=
  OrderEmbedding.ofStrictMono (Fin.castLE h) (fun _ _ hlt => hlt)

theorem indexFiber_card_le (s : Finset (Fin (∑ i, n i))) (i : Fin d) :
    (indexFiber n s i).card ≤ n i := by
  simpa using Finset.card_le_univ (indexFiber n s i)

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end
