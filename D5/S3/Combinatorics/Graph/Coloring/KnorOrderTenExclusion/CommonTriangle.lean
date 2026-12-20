/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/CommonTriangle
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/CommonTriangle.survivor_color_of_common_triangle
   digest: Color six-lists with a color common to one triangle. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorSurvivorLists

/-! Color six-lists with a color common to one triangle. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor
open Finset
open SikoraGraphPolynomial (graphPolynomial)
open scoped BigOperators

private abbrev F := ZMod 1009
private instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def matrixGraph {n : ℕ} (m : Fin n → ℕ)
    (sym : ∀ i j : Fin n, (m i).testBit j.val = true → (m j).testBit i.val = true)
    (loopless : ∀ i : Fin n, (m i).testBit i.val ≠ true) : SimpleGraph (Fin n) where
  Adj i j := (m i).testBit j.val = true
  symm.symm := sym
  loopless := ⟨loopless⟩

private instance {n} (m : Fin n → ℕ) (sym loopless) :
    DecidableRel (matrixGraph m sym loopless).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))
private def residualEdge : Fin 12 → Fin 15 := ![1, 8, 12, 9, 11, 14, 2, 5, 4, 13, 7, 10]
private def residualMasks : Fin 12 → ℕ := ![3544, 2032, 4088, 3013, 4039, 3974, 3359, 1855, 2303, 3262, 759, 893]
private def triEdges : Fin 9 → Fin 12 := ![6, 8, 7, 10, 3, 11, 4, 9, 5]
private def triMasks : Fin 9 → ℕ := ![122, 373, 474, 453, 167, 467, 175, 380, 174]
private def triExponent : Fin 9 → ℕ := ![1, 3, 3, 3, 3, 3, 3, 3, 3]
private def triResidue : F := 1001
private def shortEdges : Fin 10 → Fin 12 := ![0, 8, 10, 1, 3, 11, 4, 2, 9, 5]
private def shortMasks : Fin 10 → ℕ := ![118, 761, 969, 838, 419, 979, 431, 886, 764, 430]
private def shortExponent : Fin 3 → Fin 10 → ℕ := ![ ![4, 3, 3, 3, 3, 3, 3, 3, 3, 3],  ![3, 3, 3, 4, 3, 3, 3, 3, 3, 3],  ![3, 3, 3, 3, 3, 3, 3, 4, 3, 3]]
private def shortResidue : Fin 3 → F := ![997, 997, 994]
private def longEdges : Fin 10 → Fin 12 := ![0, 8, 7, 10, 1, 3, 11, 4, 2, 5]
private def longMasks : Fin 10 → ℕ := ![238, 1013, 955, 917, 654, 327, 931, 351, 750, 350]
private def longExponent : Fin 10 → ℕ := ![3, 4, 4, 3, 3, 3, 3, 3, 3, 3]
private def longResidue : F := 4

private def R := matrixGraph residualMasks (by decide) (by decide)
private def Tri := matrixGraph triMasks (by decide) (by decide)
private def Short := matrixGraph shortMasks (by decide) (by decide)
private def Long := matrixGraph longMasks (by decide) (by decide)

private instance : DecidableRel R.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private instance : DecidableRel Tri.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private instance : DecidableRel Short.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)
private instance : DecidableRel Long.Adj := inferInstanceAs (DecidableRel (matrixGraph ..).Adj)

private def grid {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : Finset F :=
  (Finset.range (e i + 1)).image fun i : ℕ => (i : F)

private noncomputable abbrev expVec {n : ℕ} (e : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

private theorem exponent_degree {n : ℕ} (e : Fin n → ℕ) :
    (expVec e).degree = ∑ i, e i := by
  rw [Finsupp.degree_apply]
  change (expVec e).sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

private theorem coefficientColoring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin n → ℕ) (hcard : ∀ i, (grid e i).card = e i + 1)
    (hdeg : (orientedEdges G).card ≤ ∑ i, e i) (hcoeff : verifyCoefficient G (grid e) ≠ 0)
    (L : Fin n → Finset ℚ) (hL : ∀ i, e i < (L i).card) :
    ∃ x : Fin n → ℚ, (∀ i, x i ∈ L i) ∧ ∀ i j, G.Adj i j → x i ≠ x j := by
  rw [verifyCoefficient_eq_coeff G _ (expVec e) hcard (by rwa [exponent_degree])] at hcoeff
  exact listColoring_of_zmod_coefficient 1009 G (expVec e) hcoeff L hL


set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def HasColoring {V C : Type} (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ x : V → C, (∀ v, x v ∈ L v) ∧ ∀ u v, G.Adj u v → x u ≠ x v

private def rotate : Fin 3 → Fin 3 → Fin 3 :=
  ![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]

private def aVert : Fin 3 → Fin 12 := ![0, 1, 2]
private def bVert : Fin 3 → Fin 12 := ![3, 4, 5]

private theorem large_pair {C : Type} [DecidableEq C] (A : Fin 3 → Finset C)
    (hA : ∀ i, (A i).card = 5) (hU : ((A 0 ∪ A 1) ∪ A 2).card ≤ 11) :
    ∃ k, 2 ≤ (A (rotate k 0) ∩ A (rotate k 1)).card := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change (A 1 ∩ A 2).card < 2 at h0
  change (A 2 ∩ A 0).card < 2 at h1
  change (A 0 ∩ A 1).card < 2 at h2
  rw [Finset.inter_comm (A 2)] at h1
  have hab := Finset.card_union_add_card_inter (A 0) (A 1)
  have hc := Finset.card_union_add_card_inter (A 0 ∪ A 1) (A 2)
  have hadd := Finset.card_union_le (A 0 ∩ A 2) (A 1 ∩ A 2)
  have heq : (A 0 ∪ A 1) ∩ A 2 = (A 0 ∩ A 2) ∪ (A 1 ∩ A 2) := by
    ext x
    simp only [mem_union, mem_inter]
    tauto
  rw [heq] at hc
  rw [hA 0, hA 1] at hab
  rw [hA 2] at hc
  omega

private def cycleL : Fin 3 → Fin 12 := ![6, 8, 10]
private def cycleR : Fin 3 → Fin 12 := ![7, 9, 11]
private def leftSlot : Fin 3 → Fin 10 := ![4, 6, 8]
private def rightSlot : Fin 3 → Fin 10 := ![5, 7, 9]

private theorem pair_slots : ∀ i,
    ((∃ k, leftSlot k = i) ∨ (∃ k, rightSlot k = i)) ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

private theorem rotate_exh : ∀ p i, i = rotate p 0 ∨ i = rotate p 1 ∨ i = p := by decide

private theorem hallSubsets : ∀ S : Finset (Fin 10),
    (∃ k, leftSlot k ∈ S ∧ rightSlot k ∈ S) ∨
    (S.card ≤ 7 ∧ (S.card ≤ 5 ∨ (0 ∈ S ∧ 2 ∈ S) ∨ (1 ∈ S ∧ 3 ∈ S))) := by
  decide +kernel

private def slots (a b : Fin 3) : Fin 12 → Fin 10 :=
  ![if a = 0 then 2 else 0, if a = 1 then 2 else 0, if a = 2 then 2 else 0,
    if b = 0 then 3 else 1, if b = 1 then 3 else 1, if b = 2 then 3 else 1,
    4, 5, 6, 7, 8, 9]

private theorem slots_proper : ∀ a b u v, R.Adj u v → slots a b u ≠ slots a b v := by
  decide +kernel

private theorem slotsA : ∀ a b i, slots a b (aVert i) = if a = i then 2 else 0 := by decide
private theorem slotsB : ∀ a b i, slots a b (bVert i) = if b = i then 3 else 1 := by decide
private theorem slotsCL : ∀ a b k, slots a b (cycleL k) = leftSlot k := by decide
private theorem slotsCR : ∀ a b k, slots a b (cycleR k) = rightSlot k := by decide

private theorem vert_exh : ∀ v, (∃ i, aVert i = v) ∨ (∃ i, bVert i = v) ∨
    (∃ i, cycleL i = v) ∨ (∃ i, cycleR i = v) := by decide

private theorem disj_from_noTriple {C : Type} [DecidableEq C] (A : Fin 3 → Finset C)
    (h : ¬ ∃ c, ∀ i, c ∈ A i) (k : Fin 3) :
    Disjoint (A (rotate k 0) ∩ A (rotate k 1)) (A k) := by
  rw [Finset.disjoint_left]
  intro c hc hk
  obtain ⟨h0,h1⟩ := Finset.mem_inter.mp hc
  exact h ⟨c, fun i => by rcases rotate_exh k i with rfl | rfl | rfl <;> assumption⟩

private theorem residual_hall (L : Fin 12 → Finset ℚ) (hL : ∀ v, (L v).card = 5)
    (hpot : (univ.biUnion L).card ≤ 11)
    (hA : ¬ ∃ c, ∀ i, c ∈ L (aVert i)) (hB : ¬ ∃ c, ∀ i, c ∈ L (bVert i))
    (hC : ∀ k, Disjoint (L (cycleL k)) (L (cycleR k))) : HasColoring R L := by
  have hu (f : Fin 3 → Fin 12) : ((L (f 0) ∪ L (f 1)) ∪ L (f 2)).card ≤ 11 :=
    (card_le_card (by
      intro c hc
      simp only [mem_union] at hc
      rcases hc with (h | h) | h
      all_goals exact mem_biUnion.mpr ⟨_, mem_univ _, h⟩)).trans hpot
  obtain ⟨a, ha⟩ := large_pair (L ∘ aVert) (fun i => hL _) (hu aVert)
  obtain ⟨b, hb⟩ := large_pair (L ∘ bVert) (fun i => hL _) (hu bVert)
  let A := L (aVert (rotate a 0)) ∩ L (aVert (rotate a 1))
  let B := L (bVert (rotate b 0)) ∩ L (bVert (rotate b 1))
  let M : Fin 10 → Finset ℚ :=
    ![A, B, L (aVert a), L (bVert b), L (cycleL 0), L (cycleR 0), L (cycleL 1),
      L (cycleR 1), L (cycleL 2), L (cycleR 2)]
  have hml (k) : M (leftSlot k) = L (cycleL k) := by fin_cases k <;> rfl
  have hmr (k) : M (rightSlot k) = L (cycleR k) := by fin_cases k <;> rfl
  have hall (S : Finset (Fin 10)) : S.card ≤ (S.biUnion M).card := by
    have hs {i : Fin 10} (hi : i ∈ S) : M i ⊆ S.biUnion M :=
      fun c hc => mem_biUnion.mpr ⟨i, hi, hc⟩
    have hp {i j : Fin 10} (hi : i ∈ S) (hj : j ∈ S) :
        (M i ∪ M j).card ≤ (S.biUnion M).card :=
      card_le_card (union_subset (hs hi) (hs hj))
    rcases hallSubsets S with ⟨k, hkl, hkr⟩ | ⟨h7, h5 | hA' | hB'⟩
    · have h := hp hkl hkr
      rw [hml, hmr, card_union_of_disjoint (hC k), hL, hL] at h
      exact (by simpa using card_le_univ S : S.card ≤ 10).trans h
    · by_cases h : ∃ i ∈ S, i ≠ 0 ∧ i ≠ 1
      · obtain ⟨i, hi, h0, h1⟩ := h
        have hcard : 5 = (M i).card := by
          rcases pair_slots i with ((⟨k, rfl⟩ | ⟨k, rfl⟩)) | rfl | rfl | rfl | rfl
          · rw [hml, hL]
          · rw [hmr, hL]
          · exact (h0 rfl).elim
          · exact (h1 rfl).elim
          · exact (hL _).symm
          · exact (hL _).symm
        exact h5.trans (hcard.le.trans (card_le_card (hs hi)))
      · push Not at h
        have hsub : S ⊆ ({0,1} : Finset (Fin 10)) := by
          intro i hi
          simp only [mem_insert, mem_singleton]
          by_cases h0 : i = 0
          · exact Or.inl h0
          · exact Or.inr (h i hi h0)
        have h2 : S.card ≤ 2 := (card_le_card hsub).trans (by decide)
        rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
        · simp
        · apply h2.trans
          have hmem := hsub hi
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact ha.trans (card_le_card (hs hi))
          · exact hb.trans (card_le_card (hs hi))
    · have h := hp hA'.1 hA'.2
      change (A ∪ L (aVert a)).card ≤ _ at h
      have hd : Disjoint A (L (aVert a)) := disj_from_noTriple (L ∘ aVert) hA a
      rw [card_union_of_disjoint hd, hL] at h
      change 2 ≤ A.card at ha
      omega
    · have h := hp hB'.1 hB'.2
      change (B ∪ L (bVert b)).card ≤ _ at h
      have hd : Disjoint B (L (bVert b)) := disj_from_noTriple (L ∘ bVert) hB b
      rw [card_union_of_disjoint hd, hL] at h
      change 2 ≤ B.card at hb
      omega
  obtain ⟨x, hxI, hx⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  refine ⟨x ∘ slots a b, ?_, fun u v huv => hxI.ne (slots_proper a b u v huv)⟩
  intro v
  rcases vert_exh v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · change x (slots a b (aVert i)) ∈ _
    rw [slotsA]
    split_ifs with h
    · subst i
      exact hx 2
    · have hm := Finset.mem_inter.mp (show x 0 ∈ A from hx 0)
      rcases rotate_exh a i with rfl | rfl | rfl
      · exact hm.1
      · exact hm.2
      · exact (h rfl).elim
  · change x (slots a b (bVert i)) ∈ _
    rw [slotsB]
    split_ifs with h
    · subst i
      exact hx 3
    · have hm := Finset.mem_inter.mp (show x 1 ∈ B from hx 1)
      rcases rotate_exh b i with rfl | rfl | rfl
      · exact hm.1
      · exact hm.2
      · exact (h rfl).elim
  · change x (slots a b (cycleL k)) ∈ _
    rw [slotsCL]
    exact hml k ▸ hx (leftSlot k)
  · change x (slots a b (cycleR k)) ∈ _
    rw [slotsCR]
    exact hmr k ▸ hx (rightSlot k)
private theorem tri_check : verifyCoefficient Tri (grid triExponent) = triResidue := by decide +kernel
private theorem short_check : ∀ k, verifyCoefficient Short (grid (shortExponent k)) = shortResidue k := by decide +kernel
private theorem long_check : verifyCoefficient Long (grid longExponent) = longResidue := by decide +kernel

private theorem extendColor {n m : ℕ} {C : Type} [DecidableEq C]
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (S : Finset (Fin n)) (e : Fin m → Fin n)
    (hidx : Function.Injective e)
    (himg : ∀ v, (∃ i, e i = v) ↔ v ∉ S)
    (hAdj : ∀ i j, H.Adj i j ↔ G.Adj (e i) (e j))
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (L : Fin n → Finset C) (c : C) (hc : ∀ v ∈ S, c ∈ L v)
    (h : HasColoring H (fun i => (L (e i)).erase c)) : HasColoring G L := by
  classical
  obtain ⟨z, hz, hp⟩ := h
  let x (v : Fin n) : C := if t : ∃ i, e i = v then z t.choose else c
  have hrem (i : Fin m) : x (e i) = z i := by
    unfold x
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    rw [dite_eq_left h]
    exact congrArg z (hidx h.choose_spec)
  have hout {v} (h : ¬ ∃ i, e i = v) : x v = c := by simp [x, h]
  have hSin {v} (h : ¬ ∃ i, e i = v) : v ∈ S :=
    by_contradiction fun hv => h ((himg v).mpr hv)
  have hnot (i) : z i ≠ c := Finset.ne_of_mem_erase (hz i)
  refine ⟨x, ?_, ?_⟩
  · intro v
    by_cases h : ∃ i, e i = v
    · obtain ⟨i, rfl⟩ := h
      rw [hrem]
      exact Finset.mem_of_mem_erase (hz i)
    · rw [hout h]
      exact hc v (hSin h)
  · intro u v huv
    by_cases hu : ∃ i, e i = u <;> by_cases hv : ∃ i, e i = v
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [hrem, hrem]
      exact hp _ _ ((hAdj _ _).mpr huv)
    · obtain ⟨i, rfl⟩ := hu
      rw [hrem, hout hv]
      exact hnot i
    · obtain ⟨j, rfl⟩ := hv
      rw [hout hu, hrem]
      exact (hnot j).symm
    · exact (hS u (hSin hu) v (hSin hv) huv).elim

private theorem renameColor {n : ℕ} {C : Type} {G : SimpleGraph (Fin n)}
    (f : Fin n → Fin n) (hf : Function.Involutive f)
    (hAdj : ∀ i j, G.Adj i j → G.Adj (f i) (f j))
    (L : Fin n → Finset C) (h : HasColoring G (L ∘ f)) : HasColoring G L := by
  obtain ⟨z, hz, hp⟩ := h
  exact ⟨z ∘ f, fun v => by simpa only [Function.comp_apply, hf v] using hz (f v),
    fun _ _ huv => hp _ _ (hAdj _ _ huv)⟩

private def triSet : Finset (Fin 12) := {0, 1, 2}
private def shortSet : Finset (Fin 12) := {6, 7}
private def longSet : Finset (Fin 12) := {6, 9}

private theorem tri_idx : Function.Injective triEdges := by decide
private theorem short_idx : Function.Injective shortEdges := by decide
private theorem long_idx : Function.Injective longEdges := by decide
private theorem tri_img : ∀ v, (∃ i, triEdges i = v) ↔ v ∉ triSet := by decide
private theorem short_img : ∀ v, (∃ i, shortEdges i = v) ↔ v ∉ shortSet := by decide
private theorem long_img : ∀ v, (∃ i, longEdges i = v) ↔ v ∉ longSet := by decide
private theorem tri_adj : ∀ i j, Tri.Adj i j ↔ R.Adj (triEdges i) (triEdges j) := by decide
private theorem short_adj : ∀ i j, Short.Adj i j ↔ R.Adj (shortEdges i) (shortEdges j) := by decide
private theorem long_adj : ∀ i j, Long.Adj i j ↔ R.Adj (longEdges i) (longEdges j) := by decide
private theorem tri_ind : ∀ u ∈ triSet, ∀ v ∈ triSet, ¬ R.Adj u v := by decide
private theorem short_ind : ∀ u ∈ shortSet, ∀ v ∈ shortSet, ¬ R.Adj u v := by decide
private theorem long_ind : ∀ u ∈ longSet, ∀ v ∈ longSet, ¬ R.Adj u v := by decide

private theorem tri_grid_card : ∀ i, (grid triExponent i).card = triExponent i + 1 := by decide
private theorem tri_degree : (orientedEdges Tri).card ≤ ∑ i, triExponent i := by decide
private theorem tri_cap : ∀ i, triExponent i < 4 := by decide

private theorem short_grid_card : ∀ k i, (grid (shortExponent k) i).card = shortExponent k i + 1 := by decide
private theorem short_degree : ∀ k, (orientedEdges Short).card ≤ ∑ i, shortExponent k i := by decide
private theorem short_cap : ∀ k i, shortExponent k i < (if shortEdges i = aVert k then 5 else 4) := by decide
private theorem short_nonzero : ∀ k, shortResidue k ≠ 0 := by decide

private theorem long_grid_card : ∀ i, (grid longExponent i).card = longExponent i + 1 := by decide
private theorem long_degree : (orientedEdges Long).card ≤ ∑ i, longExponent i := by decide
private theorem long_cap : ∀ i, longExponent i <
    (if longEdges i = 7 ∨ longEdges i = 8 then 5 else 4) := by decide

private theorem erase_four {C : Type} [DecidableEq C] (S : Finset C) (h : S.card = 5)
    (c : C) : 4 ≤ (S.erase c).card := by
  have he : S.card - 1 ≤ (S.erase c).card := Finset.pred_card_le_card_erase
  omega

private theorem residual_precolor_tri (L : Fin 12 → Finset ℚ) (hL : ∀ v, (L v).card = 5)
    (c : ℚ) (hc : ∀ i, c ∈ L (aVert i)) : HasColoring R L := by
  apply extendColor R Tri triSet triEdges tri_idx tri_img tri_adj tri_ind L c
  · intro v hv
    obtain ⟨i, rfl⟩ := (by decide : ∀ v ∈ triSet, ∃ i, aVert i = v) v hv
    exact hc i
  · apply coefficientColoring Tri triExponent tri_grid_card tri_degree
    · rw [tri_check]
      decide
    · intro i
      exact (tri_cap i).trans_le (erase_four _ (hL _) c)

private theorem residual_precolor_short (L : Fin 12 → Finset ℚ) (hL : ∀ v, (L v).card = 5)
    (c : ℚ) (hc : c ∈ L 6 ∧ c ∈ L 7) (a : Fin 3) (ha : c ∉ L (aVert a)) :
    HasColoring R L := by
  apply extendColor R Short shortSet shortEdges short_idx short_img short_adj short_ind L c
  · intro v hv
    rcases (show v = 6 ∨ v = 7 by simpa [shortSet] using hv) with rfl | rfl
    · exact hc.1
    · exact hc.2
  · apply coefficientColoring Short (shortExponent a) (short_grid_card a) (short_degree a)
    · rw [short_check]
      exact short_nonzero a
    · intro i
      apply (short_cap a i).trans_le
      split_ifs with hi
      · rw [hi, Finset.erase_eq_of_notMem ha, hL]
      · exact erase_four _ (hL _) c

private theorem residual_precolor_long (L : Fin 12 → Finset ℚ) (hL : ∀ v, (L v).card = 5)
    (c : ℚ) (hc : c ∈ L 6 ∧ c ∈ L 9) (ha : c ∉ L 7) (hb : c ∉ L 8) :
    HasColoring R L := by
  apply extendColor R Long longSet longEdges long_idx long_img long_adj long_ind L c
  · intro v hv
    rcases (show v = 6 ∨ v = 9 by simpa [longSet] using hv) with rfl | rfl
    · exact hc.1
    · exact hc.2
  · apply coefficientColoring Long longExponent long_grid_card long_degree
    · rw [long_check]
      decide
    · intro i
      apply (long_cap i).trans_le
      split_ifs with hi
      · rcases hi with hi | hi
        · rw [hi, Finset.erase_eq_of_notMem ha, hL]
        · rw [hi, Finset.erase_eq_of_notMem hb, hL]
      · exact erase_four _ (hL _) c

private def residualPerm : Fin 4 → Fin 12 → Fin 12 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![3, 5, 4, 0, 2, 1, 11, 7, 8, 10, 9, 6],
    ![1, 0, 2, 5, 4, 3, 10, 8, 7, 11, 6, 9],
    ![5, 3, 4, 1, 2, 0, 9, 8, 7, 6, 11, 10]]

private theorem residualPerm_inv : ∀ k, Function.Involutive (residualPerm k) := by
  change ∀ k i, residualPerm k (residualPerm k i) = i
  decide
private theorem residualPerm_adj : ∀ k i j, R.Adj i j → R.Adj (residualPerm k i) (residualPerm k j) := by decide
private theorem residualPerm_B : ∀ i, ∃ j, residualPerm 1 (aVert i) = bVert j := by decide
private theorem image_first_triangle : ∀ p,
    (∀ i, ∃ j, residualPerm p (aVert j) = aVert i) ∨
      (∀ i, ∃ j, residualPerm p (aVert j) = bVert i) := by decide

private theorem residual_five_rational (L : Fin 12 → Finset ℚ)
    (hL : ∀ v, 5 ≤ (L v).card) : HasColoring R L := by
  classical
  by_contra hbad
  obtain ⟨L, hL, hpot, hLbad⟩ := smallPot L hL hbad
  apply hLbad
  have hpot' : (univ.biUnion L).card ≤ 11 := by
    have h : (univ.biUnion L).card < 12 := by simpa using hpot
    omega
  by_cases hA : ∃ c, ∀ i, c ∈ L (aVert i)
  · obtain ⟨c, hc⟩ := hA
    exact residual_precolor_tri L hL c hc
  by_cases hB : ∃ c, ∀ i, c ∈ L (bVert i)
  · obtain ⟨c, hc⟩ := hB
    apply renameColor (residualPerm 1) (residualPerm_inv 1) (residualPerm_adj 1) L
    apply residual_precolor_tri _ (fun v => hL _) c
    intro i
    obtain ⟨j, hj⟩ := residualPerm_B i
    rw [hj]
    exact hc j
  by_cases hS : ∃ p c, c ∈ L (residualPerm p 6) ∧ c ∈ L (residualPerm p 7)
  · obtain ⟨p, c, hc⟩ := hS
    let M := L ∘ residualPerm p
    have ha : ∃ a, c ∉ M (aVert a) := by
      by_contra! hall
      rcases image_first_triangle p with h | h
      · apply hA
        refine ⟨c, fun i => ?_⟩
        obtain ⟨j, hj⟩ := h i
        have hm := hall j
        change c ∈ L (residualPerm p (aVert j)) at hm
        rwa [hj] at hm
      · apply hB
        refine ⟨c, fun i => ?_⟩
        obtain ⟨j, hj⟩ := h i
        have hm := hall j
        change c ∈ L (residualPerm p (aVert j)) at hm
        rwa [hj] at hm
    obtain ⟨a, ha⟩ := ha
    exact renameColor _ (residualPerm_inv p) (residualPerm_adj p) L
      (residual_precolor_short M (fun v => hL _) c hc a ha)
  by_cases hLong : ∃ c, c ∈ L 10 ∧ c ∈ L 11
  · obtain ⟨c, hc⟩ := hLong
    let p := residualPerm 2
    have hcl : c ∈ L (p 6) := hc.1
    have hcr : c ∈ L (p 9) := hc.2
    have h7 : c ∉ L (p 7) := fun h => hS ⟨2, c, hcl, h⟩
    have h8 : c ∉ L (p 8) := fun h => hS ⟨1, c, hcr, h⟩
    exact renameColor p (residualPerm_inv 2) (residualPerm_adj 2) L
      (residual_precolor_long (L ∘ p) (fun v => hL _) c ⟨hcl, hcr⟩ h7 h8)
  apply residual_hall L hL hpot' hA hB
  intro k
  rw [Finset.disjoint_left]
  intro c hcl hcr
  fin_cases k
  · exact hS ⟨0, c, hcl, hcr⟩
  · exact hS ⟨3, c, hcr, hcl⟩
  · exact hLong ⟨c, hcl, hcr⟩

private theorem rational_suffices {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (h : ∀ L : V → Finset ℚ, (∀ v, k ≤ (L v).card) → HasColoring G L) :
    ListColorable G k := by
  intro C L hL
  classical
  let P := univ.biUnion L
  let e : P ↪ ℚ := (Fintype.equivFin P).toEmbedding.trans
    ⟨fun a => (a.val : ℚ), fun a b hab => Fin.ext (by
      change (a.val : ℚ) = (b.val : ℚ) at hab
      exact_mod_cast hab)⟩
  have hP {v : V} {c : C} (hc : c ∈ L v) : c ∈ P :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩
  let emb (v : V) : ↥(L v) ↪ ℚ :=
    ⟨fun a => e ⟨a.val, hP a.property⟩, fun _ _ he =>
      Subtype.ext (congrArg (fun a : P => a.val) (e.injective he))⟩
  let M (v : V) := (L v).attach.map (emb v)
  have hM (v : V) : k ≤ (M v).card := by simpa [M] using hL v
  obtain ⟨y, hy, hproper⟩ := h M hM
  have hv (v : V) : ∃ a : L v, e ⟨a.val, hP a.property⟩ = y v := by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hy v)
    exact ⟨a, ha⟩
  choose a ha using hv
  exact ⟨fun v => (a v).val, fun v => (a v).property, fun u v hadj heq =>
    hproper u v hadj ((ha u).symm.trans ((congrArg e (Subtype.ext heq)).trans (ha v)))⟩

private theorem residual_five : ListColorable R 5 :=
  rational_suffices R 5 residual_five_rational

private def X := representativeConflict 7
private instance : DecidableRel X.Adj := representativeConflictDecidable 7

private def chosenTriangle : Finset (Fin 15) := {0, 3, 6}
private theorem firstTriangle_ind : ∀ u ∈ chosenTriangle, ∀ v ∈ chosenTriangle, ¬ X.Adj u v := by decide
private theorem residual_idx : Function.Injective residualEdge := by decide
private theorem residual_img : ∀ v, (∃ i, residualEdge i = v) ↔ v ∉ chosenTriangle := by decide
private theorem residual_adj : ∀ i j, R.Adj i j ↔ X.Adj (residualEdge i) (residualEdge j) := by decide

/-- The three independent triples in the order-ten conflict graph. -/
def survivorTriangle (t : Fin 3) : Finset (Fin 15) :=
  (![({0,3,6} : Finset (Fin 15)), {1,8,12}, {9,11,14}] : Fin 3 → Finset (Fin 15)) t

private def fullPerm : Fin 3 → Fin 15 → Fin 15 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    ![1, 0, 2, 12, 10, 13, 8, 7, 6, 9, 4, 11, 3, 5, 14],
    ![9, 1, 4, 11, 2, 7, 14, 5, 8, 0, 10, 3, 12, 13, 6]]

private theorem fullPerm_inv : ∀ k, Function.Involutive (fullPerm k) := by
  change ∀ k i, fullPerm k (fullPerm k i) = i
  decide
private theorem fullPerm_adj : ∀ k i j, X.Adj i j → X.Adj (fullPerm k i) (fullPerm k j) := by decide
private theorem fullPerm_triangle : ∀ k v, v ∈ chosenTriangle → fullPerm k v ∈ survivorTriangle k := by decide

/-- A color common to an independent triple extends to a proper coloring
from arbitrary lists of size at least six on the order-ten survivor. -/
theorem survivor_color_of_common_triangle {C : Type} [DecidableEq C]
    (L : Fin 15 → Finset C) (hL : ∀ v, 6 ≤ (L v).card)
    (t : Fin 3) (c : C) (hc : ∀ v ∈ survivorTriangle t, c ∈ L v) :
    ∃ x : Fin 15 → C, (∀ v, x v ∈ L v) ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  apply renameColor (fullPerm t) (fullPerm_inv t) (fullPerm_adj t) L
  apply extendColor X R chosenTriangle residualEdge residual_idx residual_img residual_adj
    firstTriangle_ind (L ∘ fullPerm t) c
  · intro v hv
    exact hc _ (fullPerm_triangle t v hv)
  · apply residual_five C
    intro i
    have hn : ((L ∘ fullPerm t) (residualEdge i)).card - 1 ≤
        (((L ∘ fullPerm t) (residualEdge i)).erase c).card := Finset.pred_card_le_card_erase
    have hh := hL (fullPerm t (residualEdge i))
    change 6 ≤ ((L ∘ fullPerm t) (residualEdge i)).card at hh
    omega

end D5.S3.Combinatorics.Graph.Coloring.Knor
