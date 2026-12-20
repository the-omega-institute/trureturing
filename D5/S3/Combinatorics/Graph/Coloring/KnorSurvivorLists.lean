/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorSurvivorLists
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/KnorSurvivorLists
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Small Pot Lemma and survivor list-coloring certificates reduce the ten-vertex exclusion. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorCoefficient
import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Embedding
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
/-- The checker returns 1001 modulo 1009 on the residual graph and its grid. -/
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
residual lists have at least five choices on edges 0, 1, 3, 9 and 10 and at
least four choices on each other uncolored edge after erasing both colors. -/
theorem survivor_extends_precolor_two_pairs {C : Type*} [DecidableEq C]
    (L : Fin 15 → Finset C) (c d : C)
    (hcd : c ≠ d)
    (hc : c ∈ L 2 ∧ c ∈ L 5) (hd : d ∈ L 4 ∧ d ∈ L 7)
    (hL : ∀ v ∉ ({2, 5, 4, 7} : Finset (Fin 15)),
      (if v ∈ ({0, 1, 3, 9, 10} : Finset (Fin 15)) then 5 else 4) ≤
        (((L v).erase c).erase d).card) :
    ∃ x : Fin 15 → C, (∀ v, x v ∈ L v) ∧ x 2 = c ∧ x 5 = c ∧ x 4 = d ∧ x 7 = d ∧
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
      change exponent i + 1 ≤ _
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
  have h2 : x 2 = c := by rw [hout 2 (hpre 2 (by decide)), ite_eq_left (by decide)]
  have h5 : x 5 = c := by rw [hout 5 (hpre 5 (by decide)), ite_eq_left (by decide)]
  have h4 : x 4 = d := by rw [hout 4 (hpre 4 (by decide)), ite_eq_right (by decide)]
  have h7 : x 7 = d := by rw [hout 7 (hpre 7 (by decide)), ite_eq_right (by decide)]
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
      · rw [ite_eq_left h, ite_eq_right (hdiff.mp h)]
        exact hcd
      · rw [ite_eq_right h, ite_eq_left (not_not.mp (fun hn => h (hdiff.mpr hn)))]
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

/-- The survivor is list-colorable with a common cycle color, a separate palette
of at least three core colors, and two possibly overlapping cycle palettes of
at least five colors each. Each of edges 3, 11, and 12 needs at least three
options from the union of the cycle palettes. -/
theorem survivor_color_of_cycle_palettes (L : Fin 15 → Finset C) (c : C)
    (D A B : Finset C)
    (hc : c ∈ L 2 ∧ c ∈ L 5) (hcd : c ∉ D) (hca : c ∉ A) (hcb : c ∉ B)
    (hda : Disjoint D A) (hdb : Disjoint D B)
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
  have eraseNonempty (a : C) : ((B \ used).erase a).Nonempty := by
    have h := Finset.card_le_card_sdiff_add_card (s := B \ used) (t := {a})
    simp only [Finset.sdiff_singleton_eq_erase, Finset.card_singleton] at h
    have hB := hsmall B hb
    exact Finset.card_pos.mp (by omega)
  obtain ⟨r1, hr1⟩ := eraseNonempty (left 1)
  obtain ⟨r0, hr0⟩ := eraseNonempty r1
  let right : Fin 2 → C := ![r0, r1]
  have hrMem (i : Fin 2) : right i ∈ B \ used := by
    fin_cases i
    · exact Finset.mem_of_mem_erase hr0
    · exact Finset.mem_of_mem_erase hr1
  have hrInj : Function.Injective right := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (Finset.ne_of_mem_erase hr0 h).elim
    · exact (Finset.ne_of_mem_erase hr0 h.symm).elim
    · rfl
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
  have locationL : ∀ (u : Fin 15) (i : Fin 2), slot u = exteriorLeftSlot i →
      u = (![4, 10] : Fin 2 → Fin 15) i := by decide +kernel
  have locationR : ∀ (u : Fin 15) (i : Fin 2), slot u = exteriorRightSlot i →
      u = (![7, 13] : Fin 2 → Fin 15) i := by decide +kernel
  have across : ∀ (i j : Fin 2),
      (representativeConflict 7).Adj ((![4, 10] : Fin 2 → Fin 15) i)
        ((![7, 13] : Fin 2 → Fin 15) j) → i = 1 ∧ j = 1 := by decide +kernel
  have hexterior (u v : Fin 15) (h : (representativeConflict 7).Adj u v) :
      (∀ i j : Fin 2, slot u = exteriorLeftSlot i → slot v = exteriorRightSlot j →
        i = 1 ∧ j = 1) ∧
      (∀ i j : Fin 2, slot u = exteriorRightSlot i → slot v = exteriorLeftSlot j →
        i = 1 ∧ j = 1) := by
    constructor
    · intro i j hi hj
      exact across i j (locationL u i hi ▸ locationR v j hj ▸ h)
    · intro i j hi hj
      exact (across j i (locationL v j hj ▸ locationR u i hi ▸ h.symm)).symm
  have hcCore (i : Fin 3) : c ≠ core i := fun h => hcd (h ▸ hcoreMem i)
  have hcTri (i : Fin 3) : c ≠ tri i := by
    intro h
    rcases Finset.mem_union.mp (hAB i) with hA | hB
    · exact hca (h ▸ hA)
    · exact hcb (h ▸ hB)
  have hcLeft (i : Fin 2) : c ≠ left i := fun h => hca (h ▸ hA i)
  have hcRight (i : Fin 2) : c ≠ right i := fun h => hcb (h ▸ hB i)
  have hcoreTri (i j : Fin 3) : core i ≠ tri j := by
    intro h
    rcases Finset.mem_union.mp (hAB j) with hA | hB
    · exact Finset.disjoint_left.mp hda (hcoreMem i) (h.symm ▸ hA)
    · exact Finset.disjoint_left.mp hdb (hcoreMem i) (h.symm ▸ hB)
  have hcoreLeft (i : Fin 3) (j : Fin 2) : core i ≠ left j :=
    fun h => Finset.disjoint_left.mp hda (hcoreMem i) (h.symm ▸ hA j)
  have hcoreRight (i : Fin 3) (j : Fin 2) : core i ≠ right j :=
    fun h => Finset.disjoint_left.mp hdb (hcoreMem i) (h.symm ▸ hB j)
  have hf (u v : Fin 15) (h : (representativeConflict 7).Adj u v) :
      f (slot u) ≠ f (slot v) := by
    have hne := slot_proper u v h
    have hcross := hexterior u v h
    generalize slot u = su at hne hcross ⊢
    generalize slot v = sv at hne hcross ⊢
    rcases su with i | (i | (i | (i | i))) <;> rcases sv with j | (j | (j | (j | j)))
    all_goals intro he
    all_goals simp only [f, Sum.elim_inl, Sum.elim_inr] at he
    all_goals first
      | exact hne (congrArg Sum.inl (Subsingleton.elim i j))
      | exact hcCore j he
      | exact hcCore i he.symm
      | exact hcTri j he
      | exact hcTri i he.symm
      | exact hcLeft j he
      | exact hcLeft i he.symm
      | exact hcRight j he
      | exact hcRight i he.symm
      | exact hcoreTri i j he
      | exact hcoreTri j i he.symm
      | exact hcoreLeft i j he
      | exact hcoreLeft j i he.symm
      | exact hcoreRight i j he
      | exact hcoreRight j i he.symm
      | exact huniqL i j he
      | exact huniqL j i he.symm
      | exact huniqR i j he
      | exact huniqR j i he.symm
      | exact hne (congrArg coreSlot (hcoreInj he))
      | exact hne (congrArg privateTriangleSlot (htriInj he))
      | exact hne (congrArg exteriorLeftSlot (hlInj he))
      | exact hne (congrArg exteriorRightSlot (hrInj he))
      | obtain ⟨rfl, rfl⟩ := hcross.1 i j rfl rfl
        exact Finset.ne_of_mem_erase hr1 he.symm
      | obtain ⟨rfl, rfl⟩ := hcross.2 i j rfl rfl
        exact Finset.ne_of_mem_erase hr1 he
  have hmemT (i : Fin 3) : tri i ∈ L (privateTriangleEdge i) :=
    (Finset.mem_inter.mp (htriMem i)).1
  refine ⟨f ∘ slot, ?_, rfl, rfl, hf⟩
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


section SmallPot

variable {V C : Type*} [Fintype V] [DecidableEq C]

/-- A bad k-list assignment on a finite graph can be replaced by one with
exactly k entries in every list and fewer colors in its union than vertices. -/
theorem smallPot {G : SimpleGraph V} {k : ℕ} (L : V → Finset C)
    (hL : ∀ v, k ≤ (L v).card)
    (hbad : ¬ ∃ x : V → C, (∀ v, x v ∈ L v) ∧ ∀ u v, G.Adj u v → x u ≠ x v) :
    ∃ L' : V → Finset C, (∀ v, (L' v).card = k) ∧
      (univ.biUnion L').card < Fintype.card V ∧
      ¬ ∃ x : V → C, (∀ v, x v ∈ L' v) ∧ ∀ u v, G.Adj u v → x u ≠ x v := by
  classical
  let deficient : Finset (Finset V) := univ.powerset.filter fun s => (s.biUnion L).card < s.card
  have hfind : deficient.Nonempty := by
    by_contra h
    have hall : ∀ s : Finset V, s.card ≤ (s.biUnion L).card := by
      intro s
      by_contra! hlt
      exact h ⟨s, by simp [deficient, hlt]⟩
    obtain ⟨x, hinj, hx⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    exact hbad ⟨x, hx, fun _ _ h => hinj.ne h.ne⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image deficient Finset.card hfind
  let P := S.biUnion L
  have hp : P.card < S.card := (Finset.mem_filter.mp hS).2
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  have hk : k ≤ P.card := by
    obtain ⟨v, hv⟩ := hn
    exact (hL v).trans (Finset.card_le_card (fun a ha => Finset.mem_biUnion.mpr ⟨v, hv, ha⟩))
  let outside (v : {v // v ∉ S}) : Finset C := L v.val \ P
  have hHall (T : Finset {v // v ∉ S}) : T.card ≤ (T.biUnion outside).card := by
    by_contra! ht
    let R : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTR : R.card = T.card := Finset.card_map _
    have hdisj : Disjoint S R := by
      apply Finset.disjoint_left.mpr
      intro v hvS hvR
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hvR
      exact w.property hvS
    have hcover : (S ∪ R).biUnion L ⊆ P ∪ T.biUnion outside := by
      intro a ha
      obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp ha
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv, hav⟩)
      · by_cases haP : a ∈ P
        · exact Finset.mem_union_left _ haP
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨w, hw, Finset.mem_sdiff.mpr ⟨hav, haP⟩⟩)
    have hcard : (S ∪ R).card = S.card + T.card := by
      rw [Finset.card_union_of_disjoint hdisj, hTR]
    have hlt : ((S ∪ R).biUnion L).card < (S ∪ R).card :=
      (Finset.card_le_card hcover).trans_lt ((Finset.card_union_le _ _).trans_lt (by omega))
    have href := hmax (S ∪ R) (by simp [deficient, hlt])
    omega
  obtain ⟨out, houtInj, hout⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' outside).mp hHall
  obtain ⟨A, hAP, hA⟩ := Finset.exists_subset_card_eq hk
  have htrim (v : V) : ∃ B, B ⊆ L v ∧ B.card = k := Finset.exists_subset_card_eq (hL v)
  choose B hBL hB using htrim
  let L' (v : V) := if v ∈ S then B v else A
  refine ⟨L', fun v => by unfold L'; split_ifs; exacts [hB v, hA], ?_, ?_⟩
  · have hsub : (univ.biUnion L') ⊆ P := by
      intro a ha
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ha
      by_cases hvs : v ∈ S
      · have hav : a ∈ L v := hBL v (by simpa [L', hvs] using hv)
        exact Finset.mem_biUnion.mpr ⟨v, hvs, hav⟩
      · exact hAP (by simpa [L', hvs] using hv)
    exact (Finset.card_le_card hsub).trans_lt (hp.trans_le (Finset.card_le_univ S))
  · rintro ⟨x, hx, hproper⟩
    apply hbad
    have hxS (v : V) (hv : v ∈ S) : x v ∈ L v := hBL v (by simpa [L', hv] using hx v)
    have hxP (v : V) (hv : v ∈ S) : x v ∈ P := Finset.mem_biUnion.mpr ⟨v, hv, hxS v hv⟩
    let z (v : V) := if h : v ∈ S then x v else out ⟨v, h⟩
    refine ⟨z, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ S
      · simpa [z, hv] using hxS v hv
      · simpa [z, hv] using (Finset.mem_sdiff.mp (hout ⟨v, hv⟩)).1
    · intro u v huv
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simpa [z, hu, hv] using hproper _ _ huv
      · rw [show z u = x u by simp [z, hu], show z v = out ⟨v, hv⟩ by simp [z, hv]]
        exact fun h => (Finset.mem_sdiff.mp (hout ⟨v, hv⟩)).2 (h ▸ hxP u hu)
      · rw [show z u = out ⟨u, hu⟩ by simp [z, hu], show z v = x v by simp [z, hv]]
        exact fun h => (Finset.mem_sdiff.mp (hout ⟨u, hu⟩)).2 (h.symm ▸ hxP v hv)
      · rw [show z u = out ⟨u, hu⟩ by simp [z, hu], show z v = out ⟨v, hv⟩ by simp [z, hv]]
        exact houtInj.ne (fun h => huv.ne (congrArg Subtype.val h))

end SmallPot


/-- The order-ten exclusion reduces to size-six lists on a common palette of
fourteen colors for the explicit survivor. -/
theorem orderTen_exclusion_iff_fin14 :
    ¬StrongListGapAt 10 ↔
      ∀ L : Fin 15 → Finset (Fin 14), (∀ v, (L v).card = 6) →
        ∃ x : Fin 15 → Fin 14, (∀ v, x v ∈ L v) ∧
          ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  rw [orderTen_exclusion_iff_survivor_listColorable]
  constructor
  · intro h L hL
    exact h (Fin 14) L (fun v => (hL v).ge)
  · intro h C L hL
    classical
    by_contra hbad
    obtain ⟨S, hS, hpot, hSbad⟩ := smallPot L hL hbad
    let P := univ.biUnion S
    have hp : P.card ≤ 14 := Nat.le_of_lt_succ (by simpa using hpot)
    let e : P ↪ Fin 14 := (Fintype.equivFin P).toEmbedding.trans
      (Fin.castLEEmb ((Fintype.card_coe P).trans_le hp))
    have hP {v : Fin 15} {c : C} (hc : c ∈ S v) : c ∈ P :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩
    let emb (v : Fin 15) : ↥(S v) ↪ Fin 14 :=
      ⟨fun a => e ⟨a.val, hP a.property⟩, fun _ _ hEq =>
        Subtype.ext (congrArg (fun a : P => a.val) (e.injective hEq))⟩
    let R (v : Fin 15) := (S v).attach.map (emb v)
    have hR (v : Fin 15) : (R v).card = 6 := by simp [R, hS]
    obtain ⟨y, hy, hproper⟩ := h R hR
    have hv (v : Fin 15) : ∃ a : S v, e ⟨a.val, hP a.property⟩ = y v := by
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hy v)
      exact ⟨a, ha⟩
    choose a ha using hv
    exact hSbad ⟨fun v => (a v).val, fun v => (a v).property, fun u v hadj heq =>
      hproper u v hadj ((ha u).symm.trans ((congrArg e (Subtype.ext heq)).trans (ha v)))⟩


section Supports

variable {C : Type*} [DecidableEq C]

/-- The support of a list color records exactly the vertices that can receive it. -/
def supportOfColor (L : Fin 15 → Finset C) (a : C) : Finset (Fin 15) :=
  univ.filter fun v => a ∈ L v

private theorem sum_card_supports (L : Fin 15 → Finset C) :
    (∑ a ∈ univ.biUnion L, (supportOfColor L a).card) = ∑ v : Fin 15, (L v).card := by
  classical
  let P : Finset C := univ.biUnion L
  have hsubset (v : Fin 15) : L v ⊆ P :=
    fun a ha => Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha⟩
  calc
    _ = ∑ a ∈ P, ∑ v : Fin 15, if a ∈ L v then 1 else 0 := by
      simp only [P, supportOfColor, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ v : Fin 15, ∑ a ∈ P, if a ∈ L v then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      congr 1
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun ha => ⟨hsubset v ha, ha⟩⟩

/-- When there is one large cycle color and the small supports have one of
the three indicated forms, the incidence count forces the palettes needed
by the Hall coloring of the survivor. -/
theorem survivor_color_of_support_shapes (L : Fin 15 → Finset C) (c : C)
    (hL : ∀ v, (L v).card = 6) (hpot : (univ.biUnion L).card ≤ 14)
    (hc : c ∈ L 2 ∧ c ∈ L 5) (hlarge : (supportOfColor L c).card ≤ 12)
    (hsmall : ∀ a, a ≠ c → (supportOfColor L a).card ≤ 6)
    (hshape : ∀ a, a ≠ c → (supportOfColor L a).card = 6 →
      (a ∈ L 2 ∧ a ∈ L 4 ∧ a ∈ L 10 ∧ a ∉ L 5) ∨
      (a ∈ L 5 ∧ a ∈ L 7 ∧ a ∈ L 13 ∧ a ∉ L 2) ∨
      (∀ v, a ∈ L v ↔ v ∈ ({0, 1, 6, 8, 9, 14} : Finset (Fin 15)))) :
    ∃ x : Fin 15 → C, (∀ v, x v ∈ L v) ∧ x 2 = c ∧ x 5 = c ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  classical
  let P : Finset C := univ.biUnion L
  let T := P.erase c
  have hPc : c ∈ P := Finset.mem_biUnion.mpr ⟨2, mem_univ 2, hc.1⟩
  have hP (v : Fin 15) : L v ⊆ P := fun a ha => Finset.mem_biUnion.mpr ⟨v, mem_univ v, ha⟩
  have hcard : T.card + 1 = P.card := Finset.card_erase_add_one hPc
  have hsum : (∑ a ∈ T, (supportOfColor L a).card) + (supportOfColor L c).card = 90 := by
    rw [show T = P.erase c from rfl, Finset.sum_erase_add P (fun a => (supportOfColor L a).card) hPc]
    simpa [P, hL] using sum_card_supports L
  have hcap : (∑ a ∈ T, (supportOfColor L a).card) ≤ T.card * 6 := by
    calc
      _ ≤ ∑ _a ∈ T, (6 : ℕ) := Finset.sum_le_sum fun a ha =>
        hsmall a (Finset.ne_of_mem_erase ha)
      _ = _ := by simp
  change P.card ≤ 14 at hpot
  have hT : T.card = 13 := by omega
  have hfull (a : C) (ha : a ∈ T) : (supportOfColor L a).card = 6 := by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun b hb => hsmall b (Finset.ne_of_mem_erase hb))
      (show ∃ b ∈ T, (supportOfColor L b).card < 6 from
        ⟨a, ha, lt_of_le_of_ne (hsmall a (Finset.ne_of_mem_erase ha)) hne⟩)
    have hConst : (∑ _a ∈ T, (6 : ℕ)) = 78 := by simp [hT]
    rw [hConst] at hlt
    change (∑ b ∈ T, (supportOfColor L b).card) < 78 at hlt
    omega
  let A := (L 2).erase c
  let B := (L 5).erase c
  let D := T \ (A ∪ B)
  have hA : A ⊆ T := fun a ha => Finset.mem_erase.mpr
    ⟨Finset.ne_of_mem_erase ha, hP _ (Finset.mem_of_mem_erase ha)⟩
  have hB : B ⊆ T := fun a ha => Finset.mem_erase.mpr
    ⟨Finset.ne_of_mem_erase ha, hP _ (Finset.mem_of_mem_erase ha)⟩
  have shapes (a : C) (ha : a ∈ T) := hshape a (Finset.ne_of_mem_erase ha) (hfull a ha)
  have hAshape (a : C) (ha : a ∈ A) : a ∈ L 4 ∧ a ∈ L 10 ∧ a ∉ L 5 := by
    have hm : a ∈ L 2 := Finset.mem_of_mem_erase ha
    rcases shapes a (hA ha) with h | h | h
    · exact h.2
    · exact (h.2.2.2 hm).elim
    · exact ((by decide : (2 : Fin 15) ∉ ({0, 1, 6, 8, 9, 14} : Finset _)) ((h 2).mp hm)).elim
  have hBshape (a : C) (ha : a ∈ B) : a ∈ L 7 ∧ a ∈ L 13 ∧ a ∉ L 2 := by
    have hm : a ∈ L 5 := Finset.mem_of_mem_erase ha
    rcases shapes a (hB ha) with h | h | h
    · exact (h.2.2.2 hm).elim
    · exact h.2
    · exact ((by decide : (5 : Fin 15) ∉ ({0, 1, 6, 8, 9, 14} : Finset _)) ((h 5).mp hm)).elim
  have hDshape (a : C) (ha : a ∈ D) :
      ∀ v, a ∈ L v ↔ v ∈ ({0, 1, 6, 8, 9, 14} : Finset (Fin 15)) := by
    have hta := (Finset.mem_sdiff.mp ha).1
    have hna := (Finset.mem_sdiff.mp ha).2
    have hne : a ≠ c := Finset.ne_of_mem_erase hta
    rcases shapes a hta with h | h | h
    · exact (hna (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, h.1⟩))).elim
    · exact (hna (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, h.1⟩))).elim
    · exact h
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb =>
    (hAshape a ha).2.2 (Finset.mem_of_mem_erase hb)
  have hDA : Disjoint D A := Finset.disjoint_left.mpr fun _ hd ha =>
    (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ ha)
  have hDB : Disjoint D B := Finset.disjoint_left.mpr fun _ hd hb =>
    (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_right _ hb)
  have hAcard : A.card = 5 := by simp [A, Finset.card_erase_of_mem hc.1, hL]
  have hBcard : B.card = 5 := by simp [B, Finset.card_erase_of_mem hc.2, hL]
  have hDcard : D.card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hA hB)
    change D.card + (A ∪ B).card = T.card at h
    rw [Finset.card_union_of_disjoint hAB, hAcard, hBcard, hT] at h
    omega
  have hcore (v : Fin 15) (hv : v ∈ ({0, 1, 6, 8, 9, 14} : Finset (Fin 15))) : D ⊆ L v :=
    fun a ha => (hDshape a ha v).mpr hv
  have htri (i : Fin 3) : 3 ≤ (L (privateTriangleEdge i) ∩ (A ∪ B)).card := by
    have hnot : ∀ i : Fin 3, privateTriangleEdge i ∉ ({0, 1, 6, 8, 9, 14} : Finset (Fin 15)) := by decide
    have hsub : (L (privateTriangleEdge i)).erase c ⊆ L (privateTriangleEdge i) ∩ (A ∪ B) := by
      intro a ha
      have hm := Finset.mem_of_mem_erase ha
      refine Finset.mem_inter.mpr ⟨hm, ?_⟩
      by_contra h
      have ht : a ∈ T := Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha, hP _ hm⟩
      exact hnot i ((hDshape a (Finset.mem_sdiff.mpr ⟨ht, h⟩) _).mp hm)
    have hbound := Finset.card_le_card hsub
    have herase := Finset.card_le_card_sdiff_add_card (s := L (privateTriangleEdge i)) (t := {c})
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_singleton, hL] at herase
    omega
  exact survivor_color_of_cycle_palettes L c D A B hc
    (fun h => Finset.notMem_erase c P (Finset.mem_sdiff.mp h).1)
    (Finset.notMem_erase c (L 2)) (Finset.notMem_erase c (L 5))
    hDA hDB hDcard.ge hAcard.ge hBcard.ge hcore
    ⟨fun a ha => (hAshape a ha).1, fun a ha => (hAshape a ha).2.1⟩
    ⟨fun a ha => (hBshape a ha).1, fun a ha => (hBshape a ha).2.1⟩ htri

end Supports

end D5.S3.Combinatorics.Graph.Coloring.Knor
