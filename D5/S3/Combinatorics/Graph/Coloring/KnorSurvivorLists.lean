import D5.S3.Combinatorics.Graph.Coloring.KnorCoefficient
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.NormNum.Prime

/-!
# List-coloring certificates for the order-ten survivor

The edge labels refer to the endpoint table of the ordinary classification.
After giving compatible edges 2 and 5 one color and compatible edges 4 and
7 another, the residual graph has a nonzero coefficient modulo 1009.
Hall's theorem also gives a coloring when the cycle and triangle palettes
have the structure described below.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor

open Finset MvPolynomial
open SikoraGraphPolynomial (graphPolynomial)
open scoped BigOperators

private def remainingEdge : Fin 11 → Fin 15 := ![0, 1, 3, 6, 8, 9, 10, 11, 12, 13, 14]

private def residualAdjacency : Fin 11 → ℕ :=
  ![994, 229, 2034, 2000, 1676, 839, 1967, 863, 1773, 1533, 860]

private def remainingConflict : SimpleGraph (Fin 11) where
  Adj u v := (residualAdjacency u).testBit v.val = true
  symm.symm := (by decide : ∀ u v : Fin 11, (residualAdjacency u).testBit v.val = true →
    (residualAdjacency v).testBit u.val = true)
  loopless := ⟨by decide⟩

private instance : DecidableRel remainingConflict.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

private theorem remainingConflict_adj : ∀ u v : Fin 11, remainingConflict.Adj u v ↔
    (representativeConflict 7).Adj (remainingEdge u) (remainingEdge v) := by decide +kernel

private def exponent : Fin 11 → ℕ := ![4, 4, 4, 3, 3, 4, 4, 3, 3, 3, 3]

private abbrev field := ZMod 1009

private instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def grid (i : Fin 11) : Finset field :=
  (Finset.range (exponent i + 1)).image fun i : ℕ => (i : field)

private theorem card_grid : ∀ i : Fin 11, (grid i).card = exponent i + 1 := by decide

private theorem exponent_degree :
    (Finsupp.equivFunOnFinite.symm exponent).degree = 38 := by
  rw [Finsupp.degree_apply]
  change (Finsupp.equivFunOnFinite.symm exponent).sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  change (∑ i : Fin 11, exponent i) = 38
  decide

private theorem edge_count : (orientedEdges remainingConflict).card = 38 := by decide +kernel

set_option maxRecDepth 16384 in
private theorem residue : verifyCoefficient remainingConflict grid = (1001 : field) := by
  decide +kernel

private theorem nonzero_coefficient :
    (graphPolynomial field remainingConflict).coeff (Finsupp.equivFunOnFinite.symm exponent) ≠ 0 := by
  have h := verifyCoefficient_eq_coeff remainingConflict grid
    (Finsupp.equivFunOnFinite.symm exponent) card_grid (by rw [edge_count, exponent_degree])
  rw [residue] at h
  exact h ▸ (by decide : (1001 : field) ≠ 0)

private theorem remainingEdge_injective : Function.Injective remainingEdge := by decide

private def precolored : Finset (Fin 15) := {2, 5, 4, 7}

private theorem remaining_iff (v : Fin 15) : (∃ i, remainingEdge i = v) ↔ v ∉ precolored :=
  (by decide : ∀ v : Fin 15, (∃ i, remainingEdge i = v) ↔ v ∉ precolored) v

private def firstPair : Finset (Fin 15) := {2, 5}

private theorem precolored_split :
    ∀ v ∈ precolored, v ∈ firstPair ∨ v = 4 ∨ v = 7 := by decide

private theorem precolored_compatible : ∀ u v, (representativeConflict 7).Adj u v →
    u ∈ precolored → v ∈ precolored → (u ∈ firstPair ↔ v ∉ firstPair) := by
  decide

private def needsFive : Finset (Fin 15) := {0, 1, 3, 9, 10}

/-- Distinct colors on the compatible pairs 2–5 and 4–7 extend when the
residual lists have five choices on edges 0, 1, 3, 9 and 10 and four choices
on each other uncolored edge. -/
theorem survivor_extends_precolor_two_pairs (L : Fin 15 → Finset ℚ) (c d : ℚ)
    (hcd : c ≠ d)
    (hc : c ∈ L 2 ∧ c ∈ L 5) (hd : d ∈ L 4 ∧ d ∈ L 7)
    (hL : ∀ v ∉ ({2, 5, 4, 7} : Finset (Fin 15)),
      (if v ∈ ({0, 1, 3, 9, 10} : Finset (Fin 15)) then 5 else 4) ≤
        (((L v).erase c).erase d).card) :
    ∃ x : Fin 15 → ℚ, (∀ v, x v ∈ L v) ∧ x 2 = c ∧ x 5 = c ∧ x 4 = d ∧ x 7 = d ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  classical
  have hexp : ∀ i : Fin 11,
      exponent i + 1 = if remainingEdge i ∈ needsFive then 5 else 4 := by decide
  obtain ⟨z, hzL, hz⟩ := listColoring_of_zmod_coefficient 1009 remainingConflict
    (Finsupp.equivFunOnFinite.symm exponent) nonzero_coefficient
    (fun i => ((L (remainingEdge i)).erase c).erase d) (by
      intro i
      change exponent i < _
      apply Nat.lt_of_succ_le
      rw [hexp i]
      exact hL _ ((remaining_iff _).mp ⟨i, rfl⟩))
  let x (v : Fin 15) := if h : ∃ i, remainingEdge i = v then z h.choose
    else if v ∈ firstPair then c else d
  have hrem (i : Fin 11) : x (remainingEdge i) = z i := by
    unfold x
    have hex : ∃ j, remainingEdge j = remainingEdge i := ⟨i, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg z (remainingEdge_injective hex.choose_spec)
  have hout (v : Fin 15) (h : ¬ ∃ i, remainingEdge i = v) :
      x v = if v ∈ firstPair then c else d := by
    simp [x, h]
  have hpre (v : Fin 15) (h : v ∈ precolored) : ¬ ∃ i, remainingEdge i = v :=
    fun he => (remaining_iff v).mp he h
  have h2 : x 2 = c := by rw [hout 2 (hpre 2 (by decide)), if_pos (by decide)]
  have h5 : x 5 = c := by rw [hout 5 (hpre 5 (by decide)), if_pos (by decide)]
  have h4 : x 4 = d := by rw [hout 4 (hpre 4 (by decide)), if_neg (by decide)]
  have h7 : x 7 = d := by rw [hout 7 (hpre 7 (by decide)), if_neg (by decide)]
  have havoid (i : Fin 11) : z i ≠ c ∧ z i ≠ d :=
    ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hzL i)), Finset.ne_of_mem_erase (hzL i)⟩
  refine ⟨x, ?_, h2, h5, h4, h7, ?_⟩
  · intro v
    by_cases h : ∃ i, remainingEdge i = v
    · obtain ⟨i, rfl⟩ := h
      rw [hrem]
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hzL i))
    · have hv : v ∈ precolored := by
        by_contra h'
        exact h ((remaining_iff v).mpr h')
      rcases precolored_split v hv with h' | rfl | rfl
      · have h'' : v = 2 ∨ v = 5 := by simpa [firstPair] using h'
        rcases h'' with rfl | rfl
        · exact h2.symm ▸ hc.1
        · exact h5.symm ▸ hc.2
      · exact h4.symm ▸ hd.1
      · exact h7.symm ▸ hd.2
  · intro u v huv
    by_cases hu : ∃ i, remainingEdge i = u <;> by_cases hv : ∃ i, remainingEdge i = v
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [hrem, hrem]
      exact hz i j ((remainingConflict_adj i j).mpr huv)
    · obtain ⟨i, rfl⟩ := hu
      rw [hrem, hout v hv]
      split_ifs
      · exact (havoid i).1
      · exact (havoid i).2
    · obtain ⟨j, rfl⟩ := hv
      rw [hout u hu, hrem]
      split_ifs
      · exact (havoid j).1.symm
      · exact (havoid j).2.symm
    · have hpu : u ∈ precolored := by
        by_contra h
        exact hu ((remaining_iff u).mpr h)
      have hpv : v ∈ precolored := by
        by_contra h
        exact hv ((remaining_iff v).mpr h)
      have hdiff := precolored_compatible u v huv hpu hpv
      rw [hout u hu, hout v hv]
      by_cases h : u ∈ firstPair
      · rw [if_pos h, if_neg (hdiff.mp h)]
        exact hcd
      · rw [if_neg h, if_pos (not_not.mp (fun hn => h (hdiff.mpr hn)))]
        exact hcd.symm

section Hall

variable {C : Type*} [DecidableEq C]

private theorem injective_choice_of_card {I : Type*} [Fintype I] (L : I → Finset C)
    (h : ∀ i, Fintype.card I ≤ (L i).card) :
    ∃ f : I → C, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro s
  by_cases hs : s = ∅
  · simp [hs]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact (Finset.card_le_univ s).trans ((h i).trans (Finset.card_le_card
      (fun a ha => Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)))

private abbrev Slot := Unit ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)))

private def fixedSlot : Slot := .inl ()
private def coreSlot (i : Fin 3) : Slot := .inr (.inl i)
private def privateTriangleSlot (i : Fin 3) : Slot := .inr (.inr (.inl i))
private def exteriorLeftSlot (i : Fin 2) : Slot := .inr (.inr (.inr (.inl i)))
private def exteriorRightSlot (i : Fin 2) : Slot := .inr (.inr (.inr (.inr i)))

private def slot : Fin 15 → Slot :=
  ![coreSlot 0, coreSlot 1, fixedSlot, privateTriangleSlot 0, exteriorLeftSlot 0,
    fixedSlot, coreSlot 2, exteriorRightSlot 0, coreSlot 0, coreSlot 2,
    exteriorLeftSlot 1, privateTriangleSlot 1, privateTriangleSlot 2, exteriorRightSlot 1,
    coreSlot 1]

/-- The three triangle vertices outside the six-vertex core. -/
def privateTriangleEdge : Fin 3 → Fin 15 := ![3, 11, 12]

private theorem slot_proper : ∀ x y, (representativeConflict 7).Adj x y → slot x ≠ slot y :=
  by decide +kernel

/-- The survivor is list-colorable when a common cycle color, three private
core colors, and two disjoint five-color cycle palettes are available in the
indicated lists. Each of edges 3, 11, and 12 needs three options from the
two cycle palettes together. -/
theorem survivor_color_of_cycle_palettes (L : Fin 15 → Finset C) (c : C)
    (D A B : Finset C)
    (hc : c ∈ L 2 ∧ c ∈ L 5) (hcd : c ∉ D) (hca : c ∉ A) (hcb : c ∉ B)
    (hda : Disjoint D A) (hdb : Disjoint D B) (hab : Disjoint A B)
    (hd : 3 ≤ D.card) (ha : 5 ≤ A.card) (hb : 5 ≤ B.card)
    (hcore : ∀ v ∈ ({0, 1, 6, 8, 9, 14} : Finset (Fin 15)), D ⊆ L v)
    (hleft : A ⊆ L 4 ∧ A ⊆ L 10) (hright : B ⊆ L 7 ∧ B ⊆ L 13)
    (htri : ∀ i, 3 ≤ (L (privateTriangleEdge i) ∩ (A ∪ B)).card) :
    ∃ x : Fin 15 → C, (∀ v, x v ∈ L v) ∧ x 2 = c ∧ x 5 = c ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  obtain ⟨core, hcoreInj, hcoreMem⟩ :=
    injective_choice_of_card (fun _ : Fin 3 => D) (fun _ => hd)
  obtain ⟨tri, htriInj, htriMem⟩ :=
    injective_choice_of_card (fun i => L (privateTriangleEdge i) ∩ (A ∪ B)) htri
  let used : Finset C := univ.image tri
  have hused : used.card = 3 := by
    simp [used, Finset.card_image_of_injective _ htriInj]
  have hsmall (P : Finset C) (hP : 5 ≤ P.card) : 2 ≤ (P \ used).card := by
    have hub := Finset.card_le_card_sdiff_add_card (s := P) (t := used)
    omega
  obtain ⟨left, hlInj, hlMem⟩ :=
    injective_choice_of_card (fun _ : Fin 2 => A \ used) (fun _ => hsmall A ha)
  obtain ⟨right, hrInj, hrMem⟩ :=
    injective_choice_of_card (fun _ : Fin 2 => B \ used) (fun _ => hsmall B hb)
  have hA (i : Fin 2) : left i ∈ A := (Finset.mem_sdiff.mp (hlMem i)).1
  have hB (i : Fin 2) : right i ∈ B := (Finset.mem_sdiff.mp (hrMem i)).1
  have hAB (i : Fin 3) : tri i ∈ A ∪ B := (Finset.mem_inter.mp (htriMem i)).2
  have huniqL (i : Fin 3) (j : Fin 2) : tri i ≠ left j := by
    intro h
    exact (Finset.mem_sdiff.mp (hlMem j)).2 (h ▸ Finset.mem_image_of_mem tri (Finset.mem_univ i))
  have huniqR (i : Fin 3) (j : Fin 2) : tri i ≠ right j := by
    intro h
    exact (Finset.mem_sdiff.mp (hrMem j)).2 (h ▸ Finset.mem_image_of_mem tri (Finset.mem_univ i))
  let f : Slot → C := Sum.elim (fun _ => c)
    (Sum.elim core (Sum.elim tri (Sum.elim left right)))
  have hf : Function.Injective f := by
    refine Sum.elim_injective.mpr ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
    · refine Sum.elim_injective.mpr ⟨hcoreInj, ?_, ?_⟩
      · refine Sum.elim_injective.mpr ⟨htriInj, ?_, ?_⟩
        · exact Sum.elim_injective.mpr ⟨hlInj, hrInj,
            fun i j h => Finset.disjoint_left.mp hab (hA i) (h.symm ▸ hB j)⟩
        · rintro i (j | j)
          · exact huniqL i j
          · exact huniqR i j
      · rintro i (j | (j | j)) h
        · rcases Finset.mem_union.mp (hAB j) with hm | hm
          · exact Finset.disjoint_left.mp hda (hcoreMem i) (h.symm ▸ hm)
          · exact Finset.disjoint_left.mp hdb (hcoreMem i) (h.symm ▸ hm)
        · exact Finset.disjoint_left.mp hda (hcoreMem i) (h.symm ▸ hA j)
        · exact Finset.disjoint_left.mp hdb (hcoreMem i) (h.symm ▸ hB j)
    · rintro ⟨⟩ (i | (i | (i | i))) h
      · exact hcd (h.symm ▸ hcoreMem i)
      · rcases Finset.mem_union.mp (hAB i) with hm | hm
        · exact hca (h.symm ▸ hm)
        · exact hcb (h.symm ▸ hm)
      · exact hca (h.symm ▸ hA i)
      · exact hcb (h.symm ▸ hB i)
  have hmemT (i : Fin 3) : tri i ∈ L (privateTriangleEdge i) :=
    (Finset.mem_inter.mp (htriMem i)).1
  refine ⟨f ∘ slot, ?_, rfl, rfl, fun u v h he => slot_proper u v h (hf he)⟩
  intro v
  fin_cases v
  · exact hcore 0 (by decide) (hcoreMem 0)
  · exact hcore 1 (by decide) (hcoreMem 1)
  · exact hc.1
  · exact hmemT 0
  · exact hleft.1 (hA 0)
  · exact hc.2
  · exact hcore 6 (by decide) (hcoreMem 2)
  · exact hright.1 (hB 0)
  · exact hcore 8 (by decide) (hcoreMem 0)
  · exact hcore 9 (by decide) (hcoreMem 2)
  · exact hleft.2 (hA 1)
  · exact hmemT 1
  · exact hmemT 2
  · exact hright.2 (hB 1)
  · exact hcore 14 (by decide) (hcoreMem 1)

end Hall

end D5.S3.Combinatorics.Graph.Coloring.Knor
